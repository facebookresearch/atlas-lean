/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeliveryVanRoutingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange

/-!
# DELIVERY VAN ROUTING belongs to NP

The certificate lists the arcs in tour order. Each row gives the arc, its position (starting
at one) and the running sums of the two parts of the weights. Checking adjacent rows suffices
for the walk and the prefix inequalities. The positions also let a pairwise comparison rule
out repeated endpoint pairs: two occurrences of the same pair must have the same position.
Thus containment in the instance and equality of lengths suffice for permutation, even
before we know that the instance is well formed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Arc := ℕ × ℕ × ℕ × ℕ
private abbrev Row := Arc × ℕ × ℕ × ℕ
private abbrev Bits := List Bool

private def ends (a : Arc) := (a.1, a.2.1)

private def Walk (s : ℕ) : ℕ → List Arc → Prop
  | v, [] => v = s
  | v, a :: as => a.1 = v ∧ Walk s a.2.1 as

private def Safe (z : ℤ) (as : List Arc) : Prop :=
  ∀ j ≤ as.length, z + ((as.take j).map weight).sum ≤ 0

private theorem walk_cons (s v : ℕ) (a : Arc) (as : List Arc) :
    Walk s v (a :: as) ↔ a.1 = v ∧ (a :: as).IsChain (fun x y => x.2.1 = y.1) ∧
      ((a :: as).getLast (by simp)).2.1 = s := by
  induction as generalizing v a with
  | nil => simp [Walk]
  | cons b bs ih =>
    rw [Walk, ih, List.isChain_cons_cons, List.getLast_cons_cons, eq_comm (a := b.1)]
    simp only [and_assoc]

private theorem tour_iff (s : ℕ) (as : List Arc) :
    (0 < as.length ∧ Walk s s as) ↔
      (∀ j (_h : j + 1 < as.length), as[j].2.1 = as[j + 1].1) ∧
      ∃ _h : 0 < as.length, as[0].1 = s ∧ as[as.length - 1].2.1 = s := by
  rw [← List.isChain_iff_getElem (R := fun a b : Arc => a.2.1 = b.1)]
  cases as with
  | nil => simp
  | cons a as => simp [walk_cons, List.getLast_eq_getElem, and_left_comm]

private theorem feasible_iff (i : DeliveryVanRoutingInstance) :
    DeliveryVanRoutingFeasible i ↔ ∃ as : List Arc, as.Perm i.2.1 ∧
      0 < as.length ∧ Walk i.2.2 i.2.2 as ∧ Safe 0 as := by
  have perm (as : List Arc) : as.Perm i.2.1 ↔ ∃ P, as = List.map i.2.1.get P ∧
      P.Perm (List.finRange i.2.1.length) := by
    change _ ↔ Relation.Comp (fun u p => u = List.map i.2.1.get p) List.Perm as _
    rw [List.eq_map_comp_perm]
    simp only [List.map_get_finRange]
  simp_rw [perm]
  unfold DeliveryVanRoutingFeasible
  have spec (P : List (Fin i.2.1.length)) :
      (0 < (P.map i.2.1.get).length ∧ Walk i.2.2 i.2.2 (P.map i.2.1.get) ∧
        Safe 0 (P.map i.2.1.get)) ↔
      (∀ j (_h : j + 1 < P.length), (i.2.1[P[j]]).2.1 = (i.2.1[P[j + 1]]).1) ∧
      (∃ _h : 0 < P.length, (i.2.1[P[0]]).1 = i.2.2 ∧
        (i.2.1[P[P.length - 1]]).2.1 = i.2.2) ∧
      ∀ j ≤ P.length, ((P.take j).map fun a => weight i.2.1[a]).sum ≤ 0 := by
    rw [← and_assoc, tour_iff, and_assoc]
    simp only [Safe, List.length_map, List.getElem_map, ← List.map_take, List.map_map,
      Function.comp_def, zero_add]
    rfl
  constructor
  · rintro ⟨P, hp, h⟩
    exact ⟨_, ⟨P, rfl, hp⟩, (spec P).2 h⟩
  · rintro ⟨_, ⟨P, rfl, hp⟩, h⟩
    exact ⟨P, hp, (spec P).1 h⟩

private def start (s : ℕ) : Row := ((s, s, 0, 0), 0, 0, 0)

private def nextRow (r : Row) (a : Arc) : Row :=
  (a, r.2.1 + 1, r.2.2.1 + a.2.2.1, r.2.2.2 + a.2.2.2)

private def label : Row → List Arc → List Row
  | _, [] => []
  | r, a :: as => nextRow r a :: label (nextRow r a) as

private theorem label_arcs (r : Row) (as : List Arc) : (label r as).map Prod.fst = as := by
  induction as generalizing r with
  | nil => rfl
  | cons a as ih => simp [label, ih, nextRow]

private theorem label_positions (r : Row) (as : List Arc) :
    (label r as).map (fun e => e.2.1) = List.range' (r.2.1 + 1) as.length := by
  induction as generalizing r with
  | nil => rfl
  | cons a as ih => simp [label, ih, nextRow, List.range'_succ]

private def Run (s : ℕ) : Row → List Row → Prop
  | r, [] => r.1.2.1 = s
  | r, t :: ts => t.1.1 = r.1.2.1 ∧ t = nextRow r t.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ Run s t ts

private theorem safe_cons (z : ℤ) (a : Arc) (as : List Arc) :
    Safe z (a :: as) ↔ z ≤ 0 ∧ Safe (z + weight a) as := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
    simpa [add_assoc] using h (j + 1) (by simpa)
  · rintro ⟨hz, hs⟩ (_ | j) hj
    · simpa using hz
    · simpa [add_assoc] using hs j (by simpa using hj)

private theorem run_iff (s : ℕ) (r : Row) (rs : List Row) (hr : r.2.2.1 ≤ r.2.2.2) :
    Run s r rs ↔ rs = label r (rs.map Prod.fst) ∧ Walk s r.1.2.1 (rs.map Prod.fst) ∧
      Safe ((r.2.2.1 : ℤ) - r.2.2.2) (rs.map Prod.fst) := by
  induction rs generalizing r with
  | nil => simp [Run, label, Walk, Safe, sub_nonpos.mpr (Int.ofNat_le.mpr hr)]
  | cons t ts ih =>
    rw [Run, List.map_cons, label, List.cons.injEq, Walk, safe_cons]
    have eq : (r.2.2.1 : ℤ) - r.2.2.2 + weight t.1 =
        ((nextRow r t.1).2.2.1 : ℤ) - (nextRow r t.1).2.2.2 := by
      unfold nextRow weight
      dsimp
      omega
    rw [eq]
    constructor
    · rintro ⟨ht, he, hb, ht'⟩
      obtain ⟨h₁, h₂, h₃⟩ := (ih t hb).mp ht'
      rw [← he]
      exact ⟨⟨rfl, h₁⟩, ⟨ht, h₂⟩, by omega, h₃⟩
    · rintro ⟨⟨he, h₁⟩, ⟨ht, h₂⟩, -, h₃⟩
      rw [← he] at h₁ h₃
      have hb := h₃ 0 (by simp)
      simp at hb
      have hle : t.2.2.1 ≤ t.2.2.2 := by omega
      exact ⟨ht, he, hle, (ih t hle).mpr ⟨h₁, h₂, h₃⟩⟩

private def Valid (i : DeliveryVanRoutingInstance) (rs : List Row) : Prop :=
  i.2.2 < i.1 ∧ 0 < rs.length ∧ rs.length = i.2.1.length ∧
  (∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.1 ≠ a.2.1) ∧
  (∀ r ∈ rs, r.1 ∈ i.2.1) ∧
  (∀ r ∈ rs, ∀ t ∈ rs, ends r.1 = ends t.1 → r.2.1 = t.2.1) ∧
  Run i.2.2 (start i.2.2) rs

private theorem valid_sound {i : DeliveryVanRoutingInstance} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ DeliveryVanRoutingFeasible i := by
  obtain ⟨hs, hn, hl, hw, hm, hu, hr⟩ := h
  obtain ⟨he, hwlk, hsafe⟩ := (run_iff _ _ _ (le_refl _)).mp hr
  have hp : (rs.map (fun e => e.2.1)).Nodup := by
    rw [he, label_positions]
    exact List.nodup_range'
  have hd := List.Nodup.of_map _ hp
  have hu' : ((rs.map Prod.fst).map ends).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on hd]
    exact fun r hr t ht hrt => (List.nodup_map_iff_inj_on hd).mp hp r hr t ht (hu r hr t ht hrt)
  have perm : (rs.map Prod.fst).Perm i.2.1 := by
    refine ((List.Nodup.of_map _ hu').subperm ?_).perm_of_length_le (by simp [hl])
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact hm _ hr
  refine ⟨⟨(perm.map ends).nodup_iff.mp hu', hw, hs⟩,
    (feasible_iff i).mpr ⟨_, perm, by simpa, hwlk, ?_⟩⟩
  simpa [start] using hsafe

private theorem valid_label {i : DeliveryVanRoutingInstance} {as : List Arc} (hw : WellFormed i)
    (hp : as.Perm i.2.1) (hn : 0 < as.length) (ht : Walk i.2.2 i.2.2 as) (hb : Safe 0 as) :
    Valid i (label (start i.2.2) as) := by
  let rs := label (start i.2.2) as
  have he : rs.map Prod.fst = as := label_arcs _ _
  have hl : rs.length = as.length := by rw [← List.length_map (f := Prod.fst), he]
  refine ⟨hw.2.2, hl.symm ▸ hn, hl.trans hp.length_eq, hw.2.1, ?_, ?_, ?_⟩
  · intro r hr
    apply hp.subset
    rw [← he]
    exact List.mem_map_of_mem hr
  · have hd : ((rs.map Prod.fst).map ends).Nodup := by
      rw [he]
      exact (hp.map ends).nodup_iff.mpr hw.1
    rw [List.map_map] at hd
    intro r hr t ht hrt
    have := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hd)).mp hd r hr t ht hrt
    rw [this]
  · apply (run_iff _ _ _ (le_refl _)).mpr
    change rs = label _ (rs.map Prod.fst) ∧ _
    rw [he]
    exact ⟨rfl, ht, by simpa [start] using hb⟩

/-! ### Verification on arbitrary bit strings -/

-- These total projections are used only behind decodability checks. The fields may be
-- noncanonical, so comparisons always concern decoded numbers rather than raw payloads.
private def readArc (b : Bits) : Arc :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (firstFrame (afterFrame (afterFrame b))),
    decodeNat (afterFrame (afterFrame (afterFrame b))))

private def readRow (b : Bits) : Row := (readArc (firstFrame b), (readArc b).2)

private theorem readArc_eq {b : Bits} {a : Arc} (h : bitDecode b = some a) : readArc b = a := by
  have h₁ := decode_pair_fields h
  have h₂ := decode_pair_fields h₁.2
  have h₃ := decode_pair_fields h₂.2
  exact Prod.ext (Option.some.inj h₁.1) (Prod.ext (Option.some.inj h₂.1)
    (Prod.ext (Option.some.inj h₃.1) (Option.some.inj h₃.2)))

private theorem readRow_eq {b : Bits} {r : Row} (h : bitDecode b = some r) : readRow b = r := by
  have h₁ := decode_pair_fields h
  have h₂ := decode_pair_fields h₁.2
  have h₃ := decode_pair_fields h₂.2
  exact Prod.ext (readArc_eq h₁.1) (Prod.ext (Option.some.inj h₂.1)
    (Prod.ext (Option.some.inj h₃.1) (Option.some.inj h₃.2)))

-- Prepend a row at s to one copy and append an empty frame to the other. No true row
-- has an empty payload, so the final comparison checks precisely the return to s.
private def initial (s : Bits) : Bits := delimit (delimit s ++ delimit s)

private def link (s p q : Bits) : Bool :=
  let r := readRow p
  let t := readRow q
  if q.isEmpty then decide (r.1.2.1 = decodeNat s) else
    decide (t.1.1 = r.1.2.1) && decide (r.2.1 + 1 = t.2.1) &&
    decide (r.2.2.1 + t.1.2.2.1 = t.2.2.1) && decide (r.2.2.2 + t.1.2.2.2 = t.2.2.2) &&
    !decide (t.2.2.2 < t.2.2.1)

private theorem link_step (s p : Bits) {q : Bits} {t : Row} (h : bitDecode q = some t) :
    link s p q = true ↔ t.1.1 = (readRow p).1.2.1 ∧ t = nextRow (readRow p) t.1 ∧
      t.2.2.1 ≤ t.2.2.2 := by
  have hq : q ≠ [] := by
    obtain ⟨a, b, rfl, -⟩ := decoded_pair_parts h
    intro he
    have := congrArg List.length he
    simp [length_delimit] at this
  simp only [link, List.isEmpty_iff, hq, ite_false, readRow_eq h, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, nextRow, Prod.ext_iff]
  tauto

private theorem links_iff (s : Bits) {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    all2 link s (delimit (initial s) ++ w) (w ++ delimit []) = true ↔
      Run (decodeNat s) (start (decodeNat s)) rs := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hb]
  have he : readRow (initial s) = start (decodeNat s) := by
    simp only [initial, readRow, readArc, start, firstFrame_delimit, afterFrame_delimit,
      show ∀ b : Bits, firstFrame (delimit b) = b from fun b => by
        simpa using firstFrame_delimit b [],
      show ∀ b : Bits, afterFrame (delimit b) = [] from fun b => by
        simpa using afterFrame_delimit b [], firstFrame_nil, afterFrame_nil]
    rfl
  rw [← he]
  generalize initial s = p
  have hz := all2_frames link s (p :: bs) (bs ++ [[]])
  simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, List.map_nil,
    List.flatten_nil, List.append_nil, List.length_cons, List.length_append, List.length_nil,
    Nat.zero_add, decide_true, Bool.true_and] at hz
  rw [hz]
  clear hz hb hm hw
  induction hf generalizing p with
  | nil => simp [link, Run]
  | cons h _ ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      link_step s p h, ih, readRow_eq h, Run, and_assoc]

private def legal (n : ℕ) (a : Arc) : Bool :=
  decide (a.1 < n) && decide (a.2.1 < n) && !decide (a.1 = a.2.1)

private def sameArc (a b : Arc) : Bool :=
  decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && decide (a.2.2.1 = b.2.2.1) &&
    decide (a.2.2.2 = b.2.2.2)

private def uniquePos (r t : Row) : Bool :=
  !(decide (r.1.1 = t.1.1) && decide (r.1.2.1 = t.1.2.1)) || decide (r.2.1 = t.2.1)

private def check (n arcs s w : Bits) : Bool :=
  decide (decodeNat s < decodeNat n) && frameLt [] w &&
    all2 (fun _ _ _ => true) [] w arcs &&
    allF (fun c a => legal (decodeNat c) (readArc a)) n arcs &&
    allF (fun c p => anyF (fun b a => sameArc (readRow b).1 (readArc a)) p c) arcs w &&
    allF (fun c p => allF (fun b q => uniquePos (readRow b) (readRow q)) p c) w w &&
    all2 link s (delimit (initial s) ++ w) (w ++ delimit [])

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := DeliveryVanRoutingInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

private theorem check_iff {n arcs s w : Bits} {as : List Arc} {rs : List Row}
    (ha : bitDecode arcs = some as) (hw : bitDecode w = some rs) :
    check n arcs s w = true ↔ Valid (decodeNat n, as, decodeNat s) rs := by
  unfold check
  rw [frameLt_decode hw, all2_decode (Q := fun _ _ => true) hw ha (by intros; rfl),
    allF_decode (Q := legal (decodeNat n)) ha (fun b a h => by rw [readArc_eq h]),
    allF_decode (P := fun c p => anyF (fun b a => sameArc (readRow b).1 (readArc a)) p c)
      (c := arcs) (Q := fun r => as.any (sameArc r.1)) hw (fun p r hp => by
        apply anyF_decode ha
        intro b a h
        rw [readRow_eq hp, readArc_eq h]),
    allF_decode (P := fun c p => allF (fun b q => uniquePos (readRow b) (readRow q)) p c)
      (c := w) (Q := fun r => rs.all (uniquePos r)) hw (fun p r hp => by
        apply allF_decode hw
        intro q t ht
        rw [readRow_eq hp, readRow_eq ht])]
  have hit (a : Arc) : as.any (sameArc a) = true ↔ a ∈ as := by
    have he (b : Arc) : sameArc a b = true ↔ a = b := by
      simp [sameArc, Prod.ext_iff, and_assoc]
    simp only [List.any_eq_true, he]
    exact ⟨fun ⟨b, hb, h⟩ => h.symm ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  have uniq (r t : Row) : uniquePos r t = true ↔ (ends r.1 = ends t.1 → r.2.1 = t.2.1) := by
    simp [uniquePos, ends]
    tauto
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, implies_true,
    and_true, hit, uniq, links_iff s hw, legal, Bool.not_eq_true', decide_eq_false_iff_not,
    and_assoc, show decodeNat [] = 0 from rfl]

private theorem verify_iff {x w : Bits} {i : DeliveryVanRoutingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ Valid i rs := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨ha, hs⟩ := decode_pair_fields hr
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check_iff ha hw,
    show decodeNat (firstFrame x) = i.1 from Option.some.inj hn,
    show decodeNat (afterFrame (afterFrame x)) = i.2.2 from Option.some.inj hs]

/-! ### Polynomial time -/

open Cslib.Complexity Karp FramedCNF in
-- Select both summands. Normalizing the three binary fields before framing them makes the
-- SUBSET-SUM verifier applicable even on noncanonical encodings.
private theorem polyIncrement {u v w : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (hw : IsPolyTime w) : IsPolyTime fun x =>
      decide (decodeNat (u x) + decodeNat (v x) = decodeNat (w x)) := by
  have canonical {g : Bits → Bits} (hg : IsPolyTime g) :
      IsPolyTime fun x => encodeNat (decodeNat (g x)) := by
    simp_rw [← normalizeNat_eq_encode_decode]
    exact hg.comp NormalizeMachine.isPolyTime_normalizeNat
  have packed : IsPolyTime fun x =>
      encodeSS [decodeNat (u x), decodeNat (v x)] (decodeNat (w x)) := by
    exact polyPack (canonical hw) (polyPack (canonical hu) (polyPack (canonical hv) (polyConst [])))
  convert (polyPair packed (polyConst [true, true])).comp isPolyTime_ssCheck using 2 with x
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [SSVerify.ssCheck_encode, SSVerify.pick]

private theorem polyLink : IsPolyTime fun x => link (firstFrame x) (firstFrame (afterFrame x))
    (afterFrame (afterFrame x)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := a.comp f
  have q := a.comp a
  have second := a.comp f
  have third := q.comp f
  have fourth := q.comp a
  exact polyIteB (q.comp polyIsEmpty) (polyNatEq ((p.comp f).comp second) f)
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq ((q.comp f).comp f) ((p.comp f).comp second))
      (polyIncrement (p.comp second) (polyConst [true]) (q.comp second)))
      (polyIncrement (p.comp third) ((q.comp f).comp third) (q.comp third)))
      (polyIncrement (p.comp fourth) ((q.comp f).comp fourth) (q.comp fourth)))
      (polyNotB (polyNatLt (q.comp fourth) (q.comp third))))

private theorem polyCheck {n arcs s w : Bits → Bits} (hn : IsPolyTime n)
    (ha : IsPolyTime arcs) (hs : IsPolyTime s) (hw : IsPolyTime w) :
    IsPolyTime fun x => check (n x) (arcs x) (s x) (w x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have second := a.comp f
  have third := (a.comp a).comp f
  have fourth := (a.comp a).comp a
  have l := f.comp f
  have r := a.comp f
  have legalP : IsPolyTime fun x => legal (decodeNat (firstFrame x)) (readArc (afterFrame x)) :=
    combine Bool.and (combine Bool.and (polyNatLt r f) (polyNatLt (a.comp second) f))
      (polyNotB (polyNatEq r (a.comp second)))
  have sameP : IsPolyTime fun x => sameArc (readRow (firstFrame x)).1 (readArc (afterFrame x)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatEq (l.comp f) r)
      (polyNatEq (l.comp second) (a.comp second))) (polyNatEq (l.comp third) (a.comp third)))
      (polyNatEq (l.comp fourth) (a.comp fourth))
  have uniqP : IsPolyTime fun x => uniquePos (readRow (firstFrame x)) (readRow (afterFrame x)) :=
    combine Bool.or (polyNotB (combine Bool.and (polyNatEq (l.comp f) (r.comp f))
      (polyNatEq (l.comp second) (r.comp second)))) (polyNatEq (f.comp second) (a.comp second))
  have hi : IsPolyTime fun x => initial (s x) :=
    (polyPack hs (hs.comp polyDelimit)).comp polyDelimit
  unfold check
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatLt hs hn) (polyFrameLt (polyConst []) hw))
      (polyAll2 ?_ (polyConst []) hw ha)) (polyAllF legalP hn ha))
      (polyAllF ?_ ha hw)) (polyAllF ?_ hw hw))
      (polyAll2 polyLink hs (polyPack hi hw) (polyAppend hw (polyConst (delimit []))))
  · exact polyHead (polyConst [true])
  · exact polyAnyF sameP a f
  · exact polyAllF uniqP a f

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have triple := polyDecodable_prod nat (polyDecodable_prod nat nat)
  have arc : PolyDecodable Arc := polyDecodable_prod nat triple
  have inst := polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list arc) nat)
  have cert := polyDecodable_list (polyDecodable_prod arc triple)
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have rest := x.comp polyAfterFrame
  have raw := combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (polyCheck (x.comp polyFirstFrame) (rest.comp polyFirstFrame) (rest.comp polyAfterFrame) w)
  apply polyFromRaw raw
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Certificate size -/

private def width (a : Arc) : ℕ :=
  max (max a.1.size a.2.1.size) (max a.2.2.1.size a.2.2.2.size)

private theorem arc_width {x : Bits} {i : DeliveryVanRoutingInstance} (hx : bitDecode x = some i)
    {a : Arc} (ha : a ∈ i.2.1) : width a ≤ x.length + 1 := by
  have field {q : Bits} {n : ℕ} (h : bitDecode q = some n) : n.size ≤ q.length + 1 := by
    have he : decodeNat q = n := Option.some.inj h
    have hl := Cslib.Complexity.FramedCNF.length_normalizeNat_le q
    rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
      BinaryNatEncoding.length_encodeNat] at hl
  obtain ⟨u, v, rfl, _, hv⟩ := decoded_pair_parts hx
  obtain ⟨b, c, rfl, hb, _⟩ := decoded_pair_parts hv
  have hsum := sum_le_of_decode (fun e : Arc => width e - 1) (by
    intro q e h
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
    obtain ⟨t, z, rfl, ht, hz⟩ := decoded_pair_parts hr
    obtain ⟨d, f, rfl, hd, hf⟩ := decoded_pair_parts hz
    simp only [Nat.sub_le_iff_le_add, width, max_le_iff, List.length_append, length_delimit]
    exact ⟨⟨(field hp).trans (by omega), (field ht).trans (by omega)⟩,
      (field hd).trans (by omega), (field hf).trans (by omega)⟩) hb
  have hmem : width a - 1 ≤ b.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => width e - 1) ha)).trans hsum
  simp only [List.length_append, length_delimit]
  omega

-- An addition costs at most one further bit. Charge that bit at every remaining step,
-- rather than bounding numerical values by the input length.
private theorem label_size (as : List Arc) (r : Row) (b : ℕ) (hb : 1 ≤ b)
    (hk : r.2.1.size ≤ b) (hp : r.2.2.1.size ≤ b) (hn : r.2.2.2.size ≤ b)
    (ha : ∀ a ∈ as, width a ≤ b) :
    (bitEncode (label r as)).length ≤ as.length * (38 * (b + as.length) + 19) := by
  induction as generalizing r b with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have add {x y : ℕ} (hx : x.size ≤ b) (hy : y.size ≤ b) : (x + y).size ≤ b + 1 := by
      rw [Nat.size_le, pow_succ]
      exact lt_of_lt_of_eq (Nat.add_lt_add (Nat.size_le.mp hx) (Nat.size_le.mp hy))
        (two_mul _ |>.symm.trans (Nat.mul_comm _ _))
    have wa := ha a (by simp)
    unfold width at wa
    have k := add hk (show (1 : ℕ).size ≤ b from hb)
    have p := add hp (show a.2.2.1.size ≤ b by omega)
    have n := add hn (show a.2.2.2.size ≤ b by omega)
    have rest := ih (nextRow r a) (b + 1) (by omega) k p n
      (fun z hz => (ha z (List.mem_cons_of_mem _ hz)).trans (Nat.le_succ _))
    have row : (bitEncode (nextRow r a)).length ≤ 19 * (b + 1) + 9 := by
      change (delimit (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++
        bitEncode a.2.2)) ++ (delimit (bitEncode (r.2.1 + 1)) ++
          bitEncode (r.2.2.1 + a.2.2.1, r.2.2.2 + a.2.2.2))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    change (delimit (bitEncode (nextRow r a)) ++ bitEncode (label (nextRow r a) as)).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul as.length,
      show b + (as.length + 1) = b + 1 + as.length by omega]
    omega

private theorem certificate_size {x : Bits} {i : DeliveryVanRoutingInstance} {as : List Arc}
    (hx : bitDecode x = some i) (hp : as.Perm i.2.1) :
    (bitEncode (label (start i.2.2) as)).length ≤ 95 * (x.length + 1) ^ 2 := by
  have hl := hp.length_eq.le.trans (decoded_middle_list_length_le hx)
  refine (label_size as (start i.2.2) (x.length + 1) (by omega) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (fun _ h => arc_width hx (hp.subset h))).trans ?_
  calc
    _ ≤ (x.length + 1) * (95 * (x.length + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- **DELIVERY VAN ROUTING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem deliveryVanRouting_mem_NP :
    deliveryVanRoutingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 95 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DeliveryVanRoutingInstance) x with
  | none => simp [deliveryVanRoutingDec, hx, verify]
  | some i =>
    simp only [deliveryVanRoutingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨as, hp, hn, ht, hb⟩ := (feasible_iff i).mp hf
      refine ⟨bitEncode (label (start i.2.2) as), ?_, ?_⟩
      · simpa using certificate_size hx hp
      · exact (verify_iff hx (bitDecode_bitEncode _)).mpr (valid_label hw hp hn ht hb)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs => exact valid_sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting
