/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Subperm

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP

A certificate selects `n` arc frames from the input, with distinct sources, distinct targets
and no opposite pair. The sources and targets thus both run through the vertices, giving the
required permutation. Conversely we can retain just the input frames of the permutation arcs,
so the witness is no longer than the input, even for noncanonical encodings.

A repeated frame is detected by counting. To detect repeated *values* as well, `uniqueBy`
checks that frames agreeing on a key (source, target or ordered pair) are identical.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def src (p : Bits) := decodeNat (firstFrame p)
private def dst (p : Bits) := decodeNat (afterFrame p)
private def endpoints (p : Bits) := (src p, dst p)

-- Keep the actual frames: different payloads can decode to the same pair.
private theorem input_frames {x : Bits} {n : ℕ} {E : List (ℕ × ℕ)}
    (h : bitDecode x = some (n, E)) :
    ∃ ps, undelimitBlocks (afterFrame x) = some ps ∧ ps.map endpoints = E ∧
      decodeNat (firstFrame x) = n := by
  obtain ⟨hn, he⟩ := decode_pair_fields h
  change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some E at he
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp he
  refine ⟨ps, hp, ?_, Option.some.inj hn⟩
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h he hp hm
  induction hf with
  | nil => rfl
  | cons hq _ ih =>
    obtain ⟨ha, hb⟩ := decode_pair_fields hq
    exact congrArg₂ List.cons (Prod.ext (Option.some.inj ha) (Option.some.inj hb)) ih

private def Cover (n : ℕ) (ps fs : List Bits) : Prop :=
  (∀ p ∈ fs, p ∈ ps) ∧ fs.length = n ∧ (fs.map src).Nodup ∧ (fs.map dst).Nodup ∧
    ∀ p ∈ fs, ∀ q ∈ fs, ¬ (dst p = src q ∧ dst q = src p)

private theorem Cover.feasible {n : ℕ} {ps fs : List Bits}
    (h : Cover n ps fs) (hw : WellFormed (n, ps.map endpoints)) :
    PartitionIntoHamiltonianSubgraphsFeasible (n, ps.map endpoints) := by
  obtain ⟨hsub, hl, hs, ht, hop⟩ := h
  have bounds (p) (hp : p ∈ fs) : src p < n ∧ dst p < n ∧ src p ≠ dst p :=
    hw.2 _ (List.mem_map_of_mem (hsub p hp))
  have perm : (fs.map src).Perm (List.range n) := by
    refine (hs.subperm ?_).perm_of_length_le (by simp [hl])
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bounds p hp).1
  have out (v : Fin n) : ∃ p ∈ fs, src p = v.val :=
    List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr v.isLt))
  choose edge hm he using out
  let f : Fin n → Fin n := fun v => ⟨dst (edge v), (bounds _ (hm v)).2.1⟩
  have hi : Function.Injective f := by
    intro u v huv
    have eq := List.inj_on_of_nodup_map ht (hm u) (hm v) (congrArg Fin.val huv)
    exact Fin.ext ((he u).symm.trans ((congrArg src eq).trans (he v)))
  refine ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, fun v => ?_⟩
  change (v.val, (f v).val) ∈ ps.map endpoints ∧ f v ≠ v ∧ f (f v) ≠ v
  refine ⟨List.mem_map.mpr ⟨edge v, hsub _ (hm v), Prod.ext (he v) rfl⟩, ?_, ?_⟩
  · intro hv
    exact (bounds _ (hm v)).2.2 ((he v).trans (congrArg Fin.val hv).symm)
  · intro hv
    exact hop _ (hm v) _ (hm (f v)) ⟨(he (f v)).symm, (congrArg Fin.val hv).trans (he v).symm⟩

private theorem exists_cover {n : ℕ} {ps : List Bits} (hw : WellFormed (n, ps.map endpoints))
    (hf : PartitionIntoHamiltonianSubgraphsFeasible (n, ps.map endpoints)) :
    ∃ fs, fs.Sublist ps ∧ Cover n ps fs := by
  classical
  obtain ⟨σ, hσ⟩ := hf
  let keep (p : Bits) := decide (∃ v : Fin n, src p = v.val ∧ dst p = (σ v).val)
  let fs := ps.filter keep
  have sub : fs.Sublist ps := List.filter_sublist
  have spec (p) : p ∈ fs ↔ p ∈ ps ∧ ∃ v : Fin n, src p = v.val ∧ dst p = (σ v).val := by
    simp only [fs, List.mem_filter, keep, decide_eq_true_eq]
  have key (p) (hp : p ∈ fs) (q) (hq : q ∈ fs) : src p = src q ↔ dst p = dst q := by
    obtain ⟨v, hv, hv'⟩ := ((spec p).mp hp).2
    obtain ⟨u, hu, hu'⟩ := ((spec q).mp hq).2
    rw [hv, hu, hv', hu', Fin.val_inj, Fin.val_inj, σ.injective.eq_iff]
  have hs : (fs.map src).Nodup := by
    refine ((List.Nodup.of_map endpoints hw.1).sublist sub).map_on fun p hp q hq e => ?_
    exact List.inj_on_of_nodup_map hw.1 (sub.subset hp) (sub.subset hq)
      (Prod.ext e ((key p hp q hq).mp e))
  have perm : (fs.map src).Perm (List.range n) := by
    refine (List.perm_ext_iff_of_nodup hs List.nodup_range).mpr fun a => ?_
    rw [List.mem_range, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨v, hv, -⟩ := ((spec p).mp hp).2
      exact hv.symm ▸ v.isLt
    · intro ha
      let v : Fin n := ⟨a, ha⟩
      obtain ⟨p, hp, e⟩ := List.mem_map.mp (show (v.val, (σ v).val) ∈ ps.map endpoints from
        (hσ v).1)
      exact ⟨p, (spec p).mpr ⟨hp, v, congrArg Prod.fst e, congrArg Prod.snd e⟩,
        congrArg Prod.fst e⟩
  refine ⟨fs, sub, fun _ hp => sub.subset hp, by simpa using perm.length_eq, hs, ?_, ?_⟩
  · exact (List.Nodup.of_map src hs).map_on fun p hp q hq e =>
      List.inj_on_of_nodup_map hs hp hq ((key p hp q hq).mpr e)
  · rintro p hp q hq ⟨h₁, h₂⟩
    obtain ⟨v, hv, hv'⟩ := ((spec p).mp hp).2
    obtain ⟨u, hu, hu'⟩ := ((spec q).mp hq).2
    have e₁ : σ v = u := Fin.ext (hv'.symm.trans (h₁.trans hu))
    exact (hσ v).2.2 ((congrArg σ e₁).trans (Fin.ext (hu'.symm.trans (h₂.trans hv))))

/-! ### Distinctness by decoded key -/

private def distinctFrames (x : Bits) : Bool := FrameCount.countCheck false x [true, true]

private theorem distinctFrames_iff {x : Bits} {ps : List Bits}
    (h : undelimitBlocks x = some ps) : distinctFrames x = true ↔ ps.Nodup := by
  simp only [distinctFrames, FrameCount.countCheck, h, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
  exact forall_congr' fun p => forall_congr' fun hp => by
    have := List.count_pos_iff.mpr hp
    omega

-- The multiplicity test on two frames compares the payloads bit for bit.
private def sameFrame (p q : Bits) : Bool := !distinctFrames (delimit p ++ delimit q)

private theorem sameFrame_iff (p q : Bits) : sameFrame p q = true ↔ p = q := by
  have h : undelimitBlocks (delimit p ++ delimit q) = some [p, q] := by
    simpa using undelimitBlocks_flatten_delimit [p, q]
  rw [sameFrame, Bool.not_eq_true', ← Bool.not_eq_true, distinctFrames_iff h]
  simp

private def uniqueBy {α : Type} [DecidableEq α] (key : Bits → α) (x : Bits) : Bool :=
  distinctFrames x && allF (fun xs p => allF (fun a b =>
    !decide (key a = key b) || sameFrame a b) p xs) x x

private theorem uniqueBy_iff {α : Type} [DecidableEq α] (key : Bits → α) {x : Bits}
    {ps : List Bits} (h : undelimitBlocks x = some ps) :
    uniqueBy key x = true ↔ (ps.map key).Nodup := by
  simp only [uniqueBy, Bool.and_eq_true, distinctFrames_iff h, allF, h, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, sameFrame_iff, ← imp_iff_not_or]
  exact ⟨fun ⟨hd, hi⟩ => hd.map_on hi, fun hd =>
    ⟨hd.of_map _, (List.nodup_map_iff_inj_on (hd.of_map _)).mp hd⟩⟩

private theorem polyDistinctFrames {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => distinctFrames (x s) :=
  (StreamScan.polyPair hx (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)

private theorem polySameFrame : IsPolyTime fun s => sameFrame (firstFrame s) (afterFrame s) :=
  polyNotB (polyDistinctFrames
    (polyPack polyFirstFrame (polyAfterFrame.comp StreamScan.polyDelimit)))

private theorem polyUniqueBy {α : Type} [DecidableEq α] (key : Bits → α)
    (hk : IsPolyTime fun s => decide (key (firstFrame s) = key (afterFrame s)))
    {x : Bits → Bits} (hx : IsPolyTime x) : IsPolyTime fun s => uniqueBy key (x s) := by
  unfold uniqueBy
  refine combine Bool.and (polyDistinctFrames hx) (polyAllF ?_ hx hx)
  refine polyAllF ?_ polyAfterFrame polyFirstFrame
  exact combine Bool.or (polyNotB hk) polySameFrame

/-! ### The check on the input and certificate -/

private def check (N E F : Bits) : Bool :=
  (uniqueBy endpoints E && allF (fun d p => decide (src p < decodeNat d) &&
    (decide (dst p < decodeNat d) && !decide (src p = dst p))) N E) &&
  (allF (fun es p => anyF sameFrame p es) E F && frameCountEq N F &&
    uniqueBy src F && uniqueBy dst F && allF (fun fs p => allF (fun a b =>
      !(decide (dst a = src b) && decide (dst b = src a))) p fs) F F)

private theorem check_iff {N E F : Bits} {ps fs : List Bits} (he : undelimitBlocks E = some ps)
    (hf : undelimitBlocks F = some fs) : check N E F = true ↔
    WellFormed (decodeNat N, ps.map endpoints) ∧ Cover (decodeNat N) ps fs := by
  simp only [check, Bool.and_eq_true, uniqueBy_iff _ he, uniqueBy_iff _ hf, allF, anyF,
    frameCountEq, he, hf, List.all_eq_true, List.any_eq_true, sameFrame_iff, decide_eq_true_eq,
    WellFormed, List.forall_mem_map, Cover, endpoints, Bool.not_eq_true', ← Bool.not_eq_true,
    and_assoc]
  simp

private theorem polyCheck {N E F : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hf : IsPolyTime F) : IsPolyTime fun s => check (N s) (E s) (F s) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  have hs : IsPolyTime fun s => decide (src (firstFrame s) = src (afterFrame s)) :=
    polyNatEq (a.comp a) (b.comp a)
  have ht : IsPolyTime fun s => decide (dst (firstFrame s) = dst (afterFrame s)) :=
    polyNatEq (a.comp b) (b.comp b)
  have hp : IsPolyTime fun s => decide (endpoints (firstFrame s) = endpoints (afterFrame s)) := by
    simp only [endpoints, Prod.mk.injEq, Bool.decide_and]
    exact combine Bool.and hs ht
  unfold check
  refine combine Bool.and (combine Bool.and (polyUniqueBy endpoints hp he) (polyAllF ?_ hn he))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (polyAllF ?_ he hf)
      (polyFrameCountEq hn hf)) (polyUniqueBy src hs hf)) (polyUniqueBy dst ht hf))
      (polyAllF ?_ hf hf))
  · exact combine Bool.and (polyNatLt (b.comp a) a) (combine Bool.and (polyNatLt (b.comp b) a)
      (polyNotB (polyNatEq (b.comp a) (b.comp b))))
  · exact polyAnyF polySameFrame b a
  · refine polyAllF ?_ b a
    exact polyNotB (combine Bool.and (polyNatEq (a.comp b) (b.comp a))
      (polyNatEq (b.comp b) (a.comp a)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PartitionIntoHamiltonianSubgraphsInstance) q.1).isSome &&
    check (firstFrame q.1) (afterFrame q.1) q.2

private theorem polyVerify : IsPolyTime verify := by
  have h : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp h
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  apply polyFromRaw (combine Bool.and (hd _ x)
    (polyCheck (x.comp polyFirstFrame) (x.comp polyAfterFrame) (polyAfterFrame.comp h)))
  rintro ⟨u, w⟩
  simp only [show bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-- **PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partitionIntoHamiltonianSubgraphs_mem_NP :
    partitionIntoHamiltonianSubgraphsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoHamiltonianSubgraphsInstance) x with
  | none => simp [partitionIntoHamiltonianSubgraphsDec, verify, hx]
  | some i =>
    obtain ⟨n, E⟩ := i
    obtain ⟨ps, he, rfl, rfl⟩ := input_frames hx
    simp only [partitionIntoHamiltonianSubgraphsDec, hx, decide_eq_true_eq, Polynomial.eval_X,
      verify, Option.isSome_some, Bool.true_and]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨fs, hs, hc⟩ := exists_cover hw hf
      refine ⟨(fs.map delimit).flatten, ?_, (check_iff he
        (undelimitBlocks_flatten_delimit fs)).mpr ⟨hw, hc⟩⟩
      have hlen := (hs.map delimit).flatten.length_le
      rw [← blocks_decode_sound he] at hlen
      exact hlen.trans (length_afterFrame_le x)
    · rintro ⟨w, -, hw⟩
      cases hf : undelimitBlocks w with
      | none => simp [check, frameCountEq, hf] at hw
      | some fs =>
        obtain ⟨h, hc⟩ := (check_iff he hf).mp hw
        exact ⟨h, hc.feasible h⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs
