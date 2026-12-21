/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OpenShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# OPEN-SHOP SCHEDULING belongs to NP

A certificate gives the start and finish of each task in the same row and column as its
length in the input. Lockstep scans check dimensions, durations and deadlines. A loop over
successive suffixes checks each pair of tasks in a row for disjointness, and each pair of
rows for compatibility on every processor. The two tests differ for zero-length tasks:
an empty interval never conflicts within a job, but starts on a processor must be distinct.

The loop consumes frames, not units of time or processor numbers. The certificate has one
pair of binary numbers per task, even when the deadline is large, and no rows when the job
list is empty, even when the processor count is large.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open NoWaitFlowShopScheduling (WellFormed IsOpenShopSchedule taskLength)
open ResourceConstrainedScheduling (polyAddEq blocks_of_decode length_encode_loads_le)

private abbrev Bits := List Bool
private abbrev Row := List (ℕ × ℕ)

/-! ### Comparing each frame with every later frame -/

-- A leading `true` marks a live scan. Failure leaves the empty string, a fixed point.
private def dropChecked (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  if s.headD false && allF P (firstFrame s.tail) (afterFrame s.tail) then
    true :: afterFrame s.tail
  else []

private def allLater (P : Bits → Bits → Bool) (w : Bits) : Bool :=
  ((dropChecked P)^[(bitEncode (true :: w)).length + 1] (true :: w)).headD false

private theorem polyAllLater {P : Bits → Bits → Bool}
    (h : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) : IsPolyTime (allLater P) := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have htail := polyTail.comp polyAfterFrame
  have hs : IsPolyTime (dropChecked P) :=
    polyIte (combine Bool.and (polyHead hid) (polyAllF h (polyTail.comp polyFirstFrame) htail))
      (polyAppend (polyConst [true]) htail) (polyConst [])
  have hg (s : Bits) : (bitEncode (dropChecked P s)).length ≤ (bitEncode s).length + 3 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s.tail
    simp only [List.length_tail] at this
    unfold dropChecked
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact polyHead ((polyAppend (polyConst [true]) hid).comp (hs.iterate 3 hg))

private theorem allLater_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {w : Bits} {as : List α} (hw : bitDecode w = some as) (R : α → α → Prop)
    (hP : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P x y = true ↔ R a b)) :
    allLater P w = true ↔ as.Pairwise R := by
  classical
  have len := decoded_list_length_le hw
  obtain ⟨bs, rfl, hb⟩ := blocks_of_decode hw
  unfold allLater
  suffices ∀ n, as.length ≤ n →
      (((dropChecked P)^[n] (true :: (bs.map delimit).flatten)).headD false = true ↔
        as.Pairwise R) by
    apply this
    rw [length_bitEncode_bits, List.length_cons]
    omega
  clear hw len
  induction hb with
  | nil =>
    intro n _
    simp only [List.map_nil, List.flatten_nil]
    rw [Function.iterate_fixed (show dropChecked P [true] = [true] from rfl)]
    simp
  | @cons x a xs l hx ht ih =>
    rintro (_ | n) hn
    · simp at hn
    have hd : bitDecode (xs.map delimit).flatten = some l := by
      change (undelimitBlocks (xs.map delimit).flatten).bind (List.mapM bitDecode) = some l
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      exact List.mapM_eq_some_iff_forall₂.mpr ht
    have hall : allF P x (xs.map delimit).flatten = true ↔ ∀ b ∈ l, R a b := by
      rw [allF_decode (Q := fun b => decide (R a b)) hd (fun y b hy =>
        Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hP x y a b hx hy))]
      simp [List.all_eq_true]
    simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
    rw [Function.iterate_succ_apply, List.pairwise_cons, ← hall]
    simp only [List.map_cons, List.flatten_cons, dropChecked, List.headD_cons, List.tail_cons,
      firstFrame_delimit, afterFrame_delimit, Bool.true_and]
    split
    · rename_i h
      rw [ih n hn, and_iff_right h]
    · rename_i h
      rw [Function.iterate_fixed (show dropChecked P [] = [] from rfl)]
      simp [h]

private theorem lockstep_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) (R : α → β → Prop)
    (hP : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (P c u v = true ↔ R a b)) :
    all2 P c x y = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun u v a b hu hv =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hP u v a b hu hv)),
    List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

/-! ### The verifier on the actual bit strings -/

private def onTime (d l t : Bits) : Bool :=
  decide (decodeNat (firstFrame t) + decodeNat l = decodeNat (afterFrame t)) &&
    !decide (decodeNat d < decodeNat (afterFrame t))

private def apart (u v : Bits) : Bool :=
  let a := decodeNat (firstFrame u)
  let b := decodeNat (afterFrame u)
  let c := decodeNat (firstFrame v)
  let d := decodeNat (afterFrame v)
  !decide (a < b) || !decide (c < b) || !decide (a < d) || !decide (c < d)

private def sameMachine (_ctx u v : Bits) : Bool :=
  let a := decodeNat (firstFrame u)
  let b := decodeNat (afterFrame u)
  let c := decodeNat (firstFrame v)
  let d := decodeNat (afterFrame v)
  (decide (a < c) && !decide (c < b)) || (decide (c < a) && !decide (a < d))

private def jobCheck (x l r : Bits) : Bool :=
  frameCountEq (firstFrame x) l && all2 onTime (afterFrame (afterFrame x)) l r &&
    allLater apart r

private def compareJobs (u v : Bits) : Bool := all2 sameMachine [] u v

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := OpenShopSchedulingInstance) x).isSome &&
    (bitDecode (α := List Row) w).isSome &&
    decide (decodeNat [] < decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 jobCheck x (firstFrame (afterFrame x)) w && allLater compareJobs w

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have N := polyConst []
  have htime : IsPolyTime fun s => onTime (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have t := A.comp A
    exact combine Bool.and (polyAddEq (t.comp F) (A.comp F) (t.comp A))
      (polyNotB (polyNatLt F (t.comp A)))
  have hapart : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) := by
    have a := F.comp F
    have b := F.comp A
    have c := A.comp F
    have d := A.comp A
    exact combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyNatLt a b))
      (polyNotB (polyNatLt c b))) (polyNotB (polyNatLt a d))) (polyNotB (polyNatLt c d))
  have hjob : IsPolyTime fun s => jobCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq (F.comp F) (A.comp F))
      (polyAll2 htime ((F.comp A).comp A) (A.comp F) (A.comp A)))
      ((A.comp A).comp (polyAllLater hapart))
  have hmachine : IsPolyTime fun s => sameMachine (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have a := (A.comp F).comp F
    have b := (A.comp F).comp A
    have c := (A.comp A).comp F
    have d := (A.comp A).comp A
    exact combine Bool.or (combine Bool.and (polyNatLt a c) (polyNotB (polyNatLt c b)))
      (combine Bool.and (polyNatLt c a) (polyNotB (polyNatLt a d)))
  have hpair : IsPolyTime fun s => compareJobs (firstFrame s) (afterFrame s) :=
    polyAll2 hmachine N F A
  have hinst : PolyDecodable OpenShopSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hwit : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := F.comp hu
  have W := A.comp hu
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ X) (hwit _ W)) (polyNatLt N (X.comp F)))
    (polyNatLt N ((X.comp A).comp A))) (polyAll2 hjob X ((X.comp A).comp F) W))
    (W.comp (polyAllLater hpair))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Reading the checks on decoded instances -/

private def Job (m d : ℕ) (ls : List ℕ) (r : Row) : Prop :=
  (ls.length = m ∧ List.Forall₂ (fun l t => t.1 + l = t.2 ∧ t.2 ≤ d) ls r) ∧
    r.Pairwise fun u v => Disjoint (Set.Ico u.1 u.2) (Set.Ico v.1 v.2)

private def Compatible (u v : ℕ × ℕ) : Prop :=
  (u.1 < v.1 ∧ u.2 ≤ v.1) ∨ (v.1 < u.1 ∧ v.2 ≤ u.1)

private def Pass (i : OpenShopSchedulingInstance) (rs : List Row) : Prop :=
  ((0 < i.1 ∧ 0 < i.2.2) ∧ List.Forall₂ (Job i.1 i.2.2) i.2.1 rs) ∧
    rs.Pairwise (List.Forall₂ Compatible)

private theorem jobCheck_iff {x l r : Bits} {i : OpenShopSchedulingInstance} {ls : List ℕ}
    {ts : Row} (hx : bitDecode x = some i) (hl : bitDecode l = some ls)
    (hr : bitDecode r = some ts) : jobCheck x l r = true ↔ Job i.1 i.2.2 ls ts := by
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨-, hd⟩ := decode_pair_fields hrest
  rw [jobCheck, Bool.and_eq_true, Bool.and_eq_true, frameCountEq_decode hl, Option.some.inj hm,
    decide_eq_true_eq, Job]
  refine and_congr (and_congr Iff.rfl (lockstep_iff hl hr _ ?_)) (allLater_iff hr _ ?_)
  · intro u v a b hu hv
    obtain ⟨hs, he⟩ := decode_pair_fields hv
    simp only [onTime, Option.some.inj hd, Option.some.inj hu, Option.some.inj hs,
      Option.some.inj he, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
  · intro u v a b hu hv
    obtain ⟨ha, hb⟩ := decode_pair_fields hu
    obtain ⟨hc, hd⟩ := decode_pair_fields hv
    simp only [apart, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
      Option.some.inj hd, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Set.Ico_disjoint_Ico]
    omega

private theorem verify_iff {x w : Bits} {i : OpenShopSchedulingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ Pass i rs := by
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨hl, hd⟩ := decode_pair_fields hrest
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, Option.some.inj hm, Option.some.inj hd, show decodeNat [] = 0 from rfl,
    Pass]
  refine and_congr (and_congr Iff.rfl (lockstep_iff hl hw _ fun _ _ _ _ => jobCheck_iff hx))
    (allLater_iff hw _ ?_)
  intro u v a b hu hv
  refine lockstep_iff hu hv Compatible ?_
  intro s t p q hs ht
  obtain ⟨ha, hb⟩ := decode_pair_fields hs
  obtain ⟨hc, hd⟩ := decode_pair_fields ht
  simp only [sameMachine, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    Option.some.inj hd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Compatible]

/-! ### A passing certificate supplies a schedule -/

private theorem sound {i : OpenShopSchedulingInstance} {rs : List Row} (h : Pass i rs) :
    WellFormed i ∧ OpenShopSchedulingFeasible i := by
  obtain ⟨⟨⟨hm, hd⟩, hj⟩, hp⟩ := h
  let row (j : Fin i.2.1.length) := rs.get ⟨j.val, hj.length_eq ▸ j.isLt⟩
  have job (j : Fin i.2.1.length) : Job i.1 i.2.2 (i.2.1.get j) (row j) :=
    hj.get j.isLt (hj.length_eq ▸ j.isLt)
  have len (j : Fin i.2.1.length) : (row j).length = i.1 :=
    (job j).1.2.length_eq.symm.trans (job j).1.1
  let t (p : Fin i.1) (j : Fin i.2.1.length) := (row j).get ⟨p.val, (len j).symm ▸ p.isLt⟩
  have fits (p : Fin i.1) (j : Fin i.2.1.length) :
      (t p j).1 + taskLength i p j = (t p j).2 ∧ (t p j).2 ≤ i.2.2 := by
    have hlt : p.val < (i.2.1.get j).length := (job j).1.1.symm ▸ p.isLt
    rw [taskLength, List.getD_eq_getElem _ _ hlt]
    exact (job j).1.2.get hlt ((len j).symm ▸ p.isLt)
  have sep (p : Fin i.1) (j k : Fin i.2.1.length) (hjk : j < k) :
      Compatible (t p j) (t p k) := by
    have hrow : List.Forall₂ Compatible (row j) (row k) :=
      List.pairwise_iff_get.mp hp ⟨j.val, hj.length_eq ▸ j.isLt⟩
        ⟨k.val, hj.length_eq ▸ k.isLt⟩ hjk
    exact hrow.get ((len j).symm ▸ p.isLt) ((len k).symm ▸ p.isLt)
  have diff (p : Fin i.1) (j k : Fin i.2.1.length) (hne : j ≠ k) :
      Compatible (t p j) (t p k) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact sep p j k hlt
    · exact Or.symm (sep p k j hgt)
  have dis (j : Fin i.2.1.length) (p q : Fin i.1) (hlt : p < q) :
      Disjoint (Set.Ico (t p j).1 (t p j).2) (Set.Ico (t q j).1 (t q j).2) :=
    List.pairwise_iff_get.mp (job j).2 ⟨p.val, (len j).symm ▸ p.isLt⟩
      ⟨q.val, (len j).symm ▸ q.isLt⟩ hlt
  refine ⟨⟨hm, ?_, hd⟩, fun p j => (t p j).1, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
    exact (job j).1.1
  · intro p j k he
    by_contra hne
    rcases diff p j k hne with hlt | hgt
    · exact hlt.1.ne he
    · exact hgt.1.ne he.symm
  · intro p j k hlt
    rw [(fits p k).1]
    have hne : k ≠ j := fun e => hlt.ne (congrArg (fun a => (t p a).1) e)
    exact (diff p k j hne).resolve_right (fun h => hlt.not_ge h.1.le) |>.2
  · intro j p q hne
    rw [(fits p j).1, (fits q j).1]
    exact (lt_or_gt_of_ne hne).elim (dis j p q) (fun h => (dis j q p h).symm)
  · intro p j
    exact (fits p j).1.trans_le (fits p j).2

private def certificate (i : OpenShopSchedulingInstance)
    (σ : Fin i.1 → Fin i.2.1.length → ℕ) : List Row :=
  List.ofFn fun j => List.ofFn fun p => (σ p j, σ p j + taskLength i p j)

private theorem complete {i : OpenShopSchedulingInstance} {σ : Fin i.1 → Fin i.2.1.length → ℕ}
    (hw : WellFormed i) (hs : IsOpenShopSchedule i σ) : Pass i (certificate i σ) := by
  obtain ⟨hinj, hproc, hdis, hend⟩ := hs
  refine ⟨⟨⟨hw.1, hw.2.2⟩, List.forall₂_of_length_eq_of_get (by simp [certificate]) ?_⟩,
    List.pairwise_ofFn.mpr ?_⟩
  · intro j hj hj'
    have hl := hw.2.1 _ (List.get_mem i.2.1 ⟨j, hj⟩)
    simp only [certificate, List.get_ofFn]
    refine ⟨⟨hl, List.forall₂_of_length_eq_of_get (hl.trans List.length_ofFn.symm) ?_⟩,
      List.pairwise_ofFn.mpr (fun p q hpq => hdis _ p q hpq.ne)⟩
    intro p hp hp'
    rw [List.get_ofFn]
    refine ⟨?_, hend _ _⟩
    exact congrArg (σ ⟨p, hl ▸ hp⟩ ⟨j, hj⟩ + ·) (List.getD_eq_getElem _ 0 hp).symm
  · intro j k hjk
    refine List.forall₂_of_length_eq_of_get (by simp) ?_
    intro p hp hp'
    rw [List.get_ofFn, List.get_ofFn]
    let a : Fin i.1 := ⟨p, by simpa using hp⟩
    have hne : σ a j ≠ σ a k := (hinj a).ne hjk.ne
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact Or.inl ⟨lt, hproc a k j lt⟩
    · exact Or.inr ⟨gt, hproc a j k gt⟩

/-! ### The certificate is quadratic in the raw input length -/

private theorem rows_bound {m d : ℕ} {jobs : List (List ℕ)} {rs : List Row}
    (h : List.Forall₂ (Job m d) jobs rs) :
    (bitEncode rs).length ≤ (jobs.map List.length).sum * (12 * d.size + 6) + jobs.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons l r ls rs hj _ ih =>
    have hlen := hj.1.2.length_eq
    have hr := length_encode_loads_le r d.size fun t ht => by
      obtain ⟨⟨p, hp⟩, rfl⟩ := List.mem_iff_get.mp ht
      obtain ⟨he, hd⟩ := hj.1.2.get (hlen.symm ▸ hp) hp
      exact ⟨Nat.size_le_size ((Nat.le_add_right _ _).trans (he.trans_le hd)),
        Nat.size_le_size hd⟩
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [← hlen] at hr
    simp only [List.length_append, length_delimit, List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem certificate_bound {x : Bits} {i : OpenShopSchedulingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (h : Pass i rs) :
    (bitEncode rs).length ≤ 19 * (x.length + 1) ^ 2 := by
  obtain ⟨m, jobs, d⟩ := i
  have hn := decoded_middle_list_length_le hx
  obtain ⟨a, b, hx', -, hb⟩ := decoded_pair_parts hx
  obtain ⟨u, v, hb', hu, hv⟩ := decoded_pair_parts hb
  have ht := sum_le_of_decode (α := List ℕ) List.length (fun _ _ => decoded_list_length_le) hu
  have hd := Cslib.Complexity.FramedCNF.length_normalizeNat_le v
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hv,
    BinaryNatEncoding.length_encodeNat] at hd
  have hlen : x.length = 2 * a.length + 1 + (2 * u.length + 1 + v.length) := by
    rw [hx', hb', List.length_append, List.length_append, length_delimit, length_delimit]
  calc
    (bitEncode rs).length ≤ (jobs.map List.length).sum * (12 * d.size + 6) + jobs.length :=
      rows_bound h.1.2
    _ ≤ x.length * (12 * (x.length + 1) + 6) + x.length :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) hn
    _ ≤ 19 * (x.length + 1) ^ 2 := by nlinarith

/-- **OPEN-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem openShopScheduling_mem_NP :
    openShopSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 19 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OpenShopSchedulingInstance) x with
  | none => simp [openShopSchedulingDec, verify, hx]
  | some i =>
    simp only [openShopSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs⟩
      have h := complete hw hs
      refine ⟨bitEncode (certificate i σ), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr h⟩
      simpa using certificate_bound hx h
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling
