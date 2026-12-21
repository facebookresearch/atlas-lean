/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange

/-!
# Unit tasks with chain precedences: membership in NP

The certificate lists starting times in task order, followed by a list of `K` slots
covering all late tasks, padded with zeros if necessary. The starts are distinct, so
counting slots suffices. A schedule with idle time can be compressed by replacing each
start with the number of earlier starts. This preserves strict precedence and cannot
make an on-time task late. The resulting certificate uses at most `10 (|x| + 1)²` bits.

Increasing start times along every edge rule out loops. `Compatible` checks transitivity
on pairs of edges and requires two immediate edges to share a source exactly when they
share a target. An edge is immediate if no two-edge path joins the same endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Certificate := List ℕ × List ℕ
private abbrev Edge := ℕ × ℕ

private def Split (E : List Edge) (e : Edge) : Prop :=
  ∃ g ∈ E, g.1 = e.1 ∧ (g.2, e.2) ∈ E

private def Compatible (E : List Edge) (e f : Edge) : Prop :=
  (e.2 = f.1 → (e.1, f.2) ∈ E) ∧
  (¬ Split E e → ¬ Split E f → (e.1 = f.1 ↔ e.2 = f.2))

private def Accept (i : TardyTasksUnitChainsInstance) (s l : List ℕ) : Prop :=
  0 < i.2.2 ∧ i.2.2 ≤ i.1.length ∧ l.length = i.2.2 ∧ s.Nodup ∧
  s.length = i.1.length ∧
  (∀ p ∈ s.zip i.1, 0 < p.2 ∧ (p.1 < p.2 ∨ p.1 ∈ l)) ∧
  (∀ e ∈ i.2.1, e.1 < s.length ∧ e.2 < s.length ∧ s.getD e.1 0 < s.getD e.2 0) ∧
  ∀ e ∈ i.2.1, ∀ f ∈ i.2.1, Compatible i.2.1 e f

private theorem immediate_iff {i : TardyTasksUnitChainsInstance}
    (hb : ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length)
    {a b : Task i} (h : Prec i a b) :
    ImmediatePredecessor i a b ↔ ¬ Split i.2.1 (a.val, b.val) := by
  constructor
  · rintro ⟨_, hi⟩ ⟨⟨x, y⟩, he, rfl, hy⟩
    exact hi ⟨y, (hb _ he).2⟩ ⟨he, hy⟩
  · exact fun hn => ⟨h, fun c hc => hn ⟨(a.val, c.val), hc.1, rfl, hc.2⟩⟩

private theorem compress {i : TardyTasksUnitChainsInstance} (h : TardyTasksUnitChainsFeasible i) :
    ∃ σ : Task i → ℕ, Function.Injective σ ∧ (∀ t, σ t < i.1.length) ∧
      (∀ a b, Prec i a b → σ a < σ b) ∧
      (Finset.univ.filter fun t => deadline i t < σ t + 1).card ≤ i.2.2 := by
  obtain ⟨τ, ⟨hinj, _⟩, hp, hl⟩ := h
  let before (a : Task i) := Finset.univ.filter fun b => τ b < τ a
  have hlt {a b} (hab : τ a < τ b) : (before a).card < (before b).card := by
    apply Finset.card_lt_card
    refine ⟨fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (Finset.mem_filter.mp hc).2 hab⟩, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, hab⟩))).2
  refine ⟨fun a => (before a).card, ?_, ?_, fun a b hab => hlt (hp a b hab), ?_⟩
  · intro a b he
    apply hinj
    exact le_antisymm (le_of_not_gt fun h => (hlt h).ne he.symm)
      (le_of_not_gt fun h => (hlt h).ne he)
  · intro a
    have hs : before a ⊂ Finset.univ := ⟨Finset.subset_univ _, fun h =>
      lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ a))).2⟩
    simpa [Task] using Finset.card_lt_card hs
  · refine le_trans (Finset.card_le_card ?_) hl
    intro a ha
    have hle : (before a).card ≤ τ a := by
      rw [← Finset.card_range (τ a)]
      exact Finset.card_le_card_of_injOn τ
        (fun _ hb => Finset.mem_range.mpr (Finset.mem_filter.mp hb).2) hinj.injOn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp ha).2 (Nat.succ_le_succ hle)⟩

private theorem sound {i : TardyTasksUnitChainsInstance} {s l : List ℕ}
    (h : Accept i s l) : WellFormed i ∧ TardyTasksUnitChainsFeasible i := by
  obtain ⟨hk, hkn, hl, hn, hs, hz, he, hc⟩ := h
  let σ (a : Task i) := s.getD a.val 0
  have hb : ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length := by
    rw [← hs]
    exact fun e h => ⟨(he e h).1, (he e h).2.1⟩
  have hp : ∀ a b, Prec i a b → σ a < σ b := fun a b hab =>
    (he (a.val, b.val) hab).2.2
  have hi : Function.Injective σ := by
    intro a b hab
    have ha : a.val < s.length := hs.symm ▸ a.isLt
    have hb' : b.val < s.length := hs.symm ▸ b.isLt
    unfold σ at hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb'] at hab
    have heq := List.nodup_iff_injective_getElem.mp hn
      (a₁ := ⟨a.val, ha⟩) (a₂ := ⟨b.val, hb'⟩) hab
    exact Fin.ext (congrArg (fun t : Fin s.length => t.val) heq)
  have hz' (a : Task i) : 0 < deadline i a ∧ (σ a < deadline i a ∨ σ a ∈ l) := by
    have ha : a.val < (s.zip i.1).length := by simp [hs, a.isLt]
    have hh := hz _ (List.getElem_mem ha)
    rw [List.getElem_zip] at hh
    simpa only [σ, List.getD_eq_getElem s 0 (show a.val < s.length by rw [hs]; exact a.isLt),
      deadline, List.get_eq_getElem] using hh
  refine ⟨⟨?_, hk, hkn, hb, ?_, ?_, ?_⟩, σ, ⟨hi, fun _ _ h => h⟩, hp, ?_⟩
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    exact (hz' ⟨j, hj⟩).1
  · exact { irrefl := fun a ha => lt_irrefl _ (hp a a ha)
            trans := fun a b c hab hbc =>
              (hc (a.val, b.val) hab (b.val, c.val) hbc).1 rfl }
  · intro t a b ha hb'
    exact Fin.ext (((hc (a.val, t.val) ha.1 (b.val, t.val) hb'.1).2
      ((immediate_iff hb ha.1).mp ha) ((immediate_iff hb hb'.1).mp hb')).mpr rfl)
  · intro t a b ha hb'
    exact Fin.ext (((hc (t.val, a.val) ha.1 (t.val, b.val) hb'.1).2
      ((immediate_iff hb ha.1).mp ha) ((immediate_iff hb hb'.1).mp hb')).mp rfl)
  · refine le_trans (Finset.card_le_card_of_injOn σ ?_ hi.injOn)
      ((List.toFinset_card_le l).trans hl.le)
    intro a ha
    have ht := (Finset.mem_filter.mp ha).2
    exact List.mem_toFinset.mpr ((hz' a).2.resolve_left (by omega))

private theorem complete {x : List Bool} {i : TardyTasksUnitChainsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TardyTasksUnitChainsFeasible i) :
    ∃ s l : List ℕ, (bitEncode (s, l)).length ≤ 10 * (x.length + 1) ^ 2 ∧ Accept i s l := by
  obtain ⟨hd, hk, hkn, hb, ho, hpred, hsucc⟩ := hw
  obtain ⟨σ, hi, hσ, hp, hlate⟩ := compress hf
  let late := Finset.univ.filter fun t => deadline i t < σ t + 1
  let l := late.toList.map σ ++ List.replicate (i.2.2 - late.card) 0
  have hl : l.length = i.2.2 := by simp [l, Nat.add_sub_of_le (show late.card ≤ _ from hlate)]
  refine ⟨List.ofFn σ, l, ?_, hk, hkn, hl, List.nodup_ofFn.mpr hi, List.length_ofFn, ?_, ?_, ?_⟩
  · have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
    have h₁ := bounded_nat_list_encode_length_le (List.ofFn σ) i.1.length (by simp)
      (by simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using hσ)
    have h₂ := bounded_nat_list_encode_length_le l i.1.length (hl.le.trans hkn) (by
      intro t ht
      rcases List.mem_append.mp ht with ha | ha
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
        exact hσ a
      · rw [(List.mem_replicate.mp ha).2]
        exact hk.trans_le hkn)
    change (delimit (bitEncode (List.ofFn σ)) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith
  · intro p h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_zip, List.getElem_ofFn]
    have hj' : j < i.1.length := by simpa using hj
    refine ⟨hd _ (List.getElem_mem hj'), ?_⟩
    by_cases ht : σ ⟨j, hj'⟩ < i.1[j]
    · exact Or.inl ht
    · exact Or.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨⟨j, hj'⟩,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.lt_succ_of_le (le_of_not_gt ht)⟩), rfl⟩)))
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb'⟩ := hb _ he
    simp only [List.length_ofFn]
    refine ⟨ha, hb', ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using ha),
      List.getD_eq_getElem _ _ (by simpa using hb'), List.getElem_ofFn, List.getElem_ofFn]
    exact hp ⟨a, ha⟩ ⟨b, hb'⟩ he
  · rintro ⟨a, b⟩ he ⟨c, d⟩ hf
    have hab : Prec i ⟨a, (hb _ he).1⟩ ⟨b, (hb _ he).2⟩ := he
    have hcd : Prec i ⟨c, (hb _ hf).1⟩ ⟨d, (hb _ hf).2⟩ := hf
    constructor
    · rintro (rfl : b = c)
      exact ho.trans _ _ _ hab hcd
    · intro h₁ h₂
      have ha := (immediate_iff hb hab).mpr h₁
      have hc := (immediate_iff hb hcd).mpr h₂
      constructor
      · rintro (rfl : a = c)
        exact congrArg Fin.val (hsucc _ _ _ ha hc)
      · rintro (rfl : b = d)
        exact congrArg Fin.val (hpred _ _ _ ha hc)

/-! ### Checks on the framed input -/

private abbrev Bits := List Bool

-- Canonicalize each slot before counting it: distinct payloads can decode to the same time.
private def distinctSlots (s : Bits) : Bool :=
  FrameCount.countCheck false (blocks [] (fun b => [true, b])
    (fun last => delimit (if last = some false then [true] else [])) s) [false, false]

private theorem distinctSlots_iff {s : Bits} {S : List ℕ} (hs : bitDecode s = some S) :
    distinctSlots s = true ↔ S.Nodup := by
  rw [decode_list_nat] at hs
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hs
  let close (last : Option Bool) := delimit (if last = some false then [true] else [])
  have h (qs : List Bits) : blocks [] (fun b => [true, b]) close (qs.map delimit).flatten =
      (((qs.map decodeNat).map bitEncode).map delimit).flatten := by
    induction qs with
    | nil => simp
    | cons p qs ih =>
      simp only [List.map_cons, List.flatten_cons, blocks_frame, ih, List.nil_append]
      rw [BinaryNatEncoding.bitEncode_nat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      unfold close Cslib.Complexity.FramedCNF.normalizeNat
      split <;> simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq, List.append_assoc]
  have hinj : Function.Injective (bitEncode (α := ℕ)) := by
    intro a b he
    simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := ℕ)) he
  rw [distinctSlots, blocks_decode_sound hp, h ps, FrameCount.countCheck,
    undelimitBlocks_flatten_delimit, ← List.nodup_map_iff hinj, List.nodup_iff_count_eq_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hm
  have := List.count_pos_iff.mpr hm
  omega

private def ends (e : Bits) : Edge := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private theorem ends_eq {e : Bits} {a : Edge} (h : bitDecode e = some a) : ends e = a := by
  obtain ⟨x, y⟩ := a
  obtain ⟨hx, hy⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hx) (Option.some.inj hy)

private theorem allEdges {r c : Bits} {E : List Edge} (hr : bitDecode r = some E)
    {P : Bits → Bits → Bool} {Q : Edge → Prop}
    (h : ∀ e, P c e = true ↔ Q (ends e)) : allF P c r = true ↔ ∀ a ∈ E, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hr, List.all_eq_true]
  · simp
  · intro e a he
    rw [Bool.eq_iff_iff, h, ends_eq he, decide_eq_true_iff]

private theorem anyEdge {r c : Bits} {E : List Edge} (hr : bitDecode r = some E)
    {P : Bits → Bits → Bool} {Q : Edge → Prop}
    (h : ∀ e, P c e = true ↔ Q (ends e)) : anyF P c r = true ↔ ∃ a ∈ E, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hr, List.any_eq_true]
  · simp
  · intro e a he
    rw [Bool.eq_iff_iff, h, ends_eq he, decide_eq_true_iff]

local notation "F" => firstFrame
local notation "A" => afterFrame
local infixr:65 " ⋈ " => fun a b => delimit a ++ b

private def arc (r a b : Bits) : Bool :=
  anyF (fun c e => decide ((ends c).1 = (ends e).1) &&
    decide ((ends c).2 = (ends e).2)) (a ⋈ b) r

private theorem arc_iff {r : Bits} {E : List Edge} (hr : bitDecode r = some E) (a b : Bits) :
    arc r a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold arc
  rw [anyEdge (Q := fun e => (decodeNat a, decodeNat b) = e) hr]
  · simp
  · intro e
    simp [ends, Prod.ext_iff]

private def splitEdge (r e : Bits) : Bool :=
  anyF (fun c g => decide ((ends g).1 = (ends (A c)).1) &&
    arc (F c) (A g) (A (A c))) (r ⋈ e) r

private theorem splitEdge_iff {r : Bits} {E : List Edge} (hr : bitDecode r = some E) (e : Bits) :
    splitEdge r e = true ↔ Split E (ends e) := by
  apply anyEdge hr (Q := fun g => g.1 = (ends e).1 ∧ (g.2, (ends e).2) ∈ E)
  intro g
  simp [ends, arc_iff hr]

private def compareEdges (c f : Bits) : Bool :=
  let r := F c
  let e := A c
  (!decide ((ends e).2 = (ends f).1) || arc r (F e) (A f)) &&
    (splitEdge r e || splitEdge r f ||
      (decide ((ends e).1 = (ends f).1) == decide ((ends e).2 = (ends f).2)))

private def chains (r : Bits) : Bool :=
  allF (fun u e => allF compareEdges (u ⋈ e) u) r r

private theorem chains_iff {r : Bits} {E : List Edge} (hr : bitDecode r = some E) :
    chains r = true ↔ ∀ e ∈ E, ∀ f ∈ E, Compatible E e f := by
  apply allEdges hr
  intro e
  apply allEdges hr
  intro f
  have iffCheck (a b : Prop) [Decidable a] [Decidable b] :
      (decide a == decide b) = true ↔ (a ↔ b) := by
    rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [compareEdges, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, arc_iff hr, splitEdge_iff hr,
    iffCheck, Compatible, ends]
  tauto

private def scheduled (s e : Bits) : Bool :=
  frameLt (F e) s && frameLt (A e) s &&
    decide (decodeNat (frameAt (F e) s) < decodeNat (frameAt (A e) s))

private theorem scheduled_iff {s : Bits} {S : List ℕ} (hs : bitDecode s = some S) (e : Bits) :
    scheduled s e = true ↔ (ends e).1 < S.length ∧ (ends e).2 < S.length ∧
      S.getD (ends e).1 0 < S.getD (ends e).2 0 := by
  simp only [scheduled, frameLt_decode hs, ends, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  apply and_congr_right
  intro ha
  apply and_congr_right
  intro hb
  rw [Option.some.inj (frameAt_decode hs ha), Option.some.inj (frameAt_decode hs hb),
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]

private def onTimeOrListed (l a d : Bits) : Bool :=
  decide (0 < decodeNat d) && (decide (decodeNat a < decodeNat d) ||
    anyF (fun b t => decide (decodeNat b = decodeNat t)) a l)

private def raw (x w : Bits) : Bool :=
  let d := F x
  let r := F (A x)
  let k := A (A x)
  let s := F w
  let l := A w
  decide (0 < decodeNat k) && (frameLt k d || frameCountEq k d) && frameCountEq k l &&
    distinctSlots s && all2 onTimeOrListed l s d && allF scheduled s r && chains r

private theorem raw_iff {x w : Bits} {i : TardyTasksUnitChainsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    raw x w = true ↔ Accept i c.1 c.2 := by
  obtain ⟨d, r, k⟩ := i
  obtain ⟨s, l⟩ := c
  obtain ⟨hd, h⟩ := decode_pair_fields hx
  obtain ⟨hr, hk⟩ := decode_pair_fields h
  obtain ⟨hs, hl⟩ := decode_pair_fields hw
  have hz := all2_decode (P := onTimeOrListed) (c := A w)
    (Q := fun a b => decide (0 < b) && (decide (a < b) || l.any (fun t => decide (a = t))))
    hs hd (by
      intro a b u v hu hv
      rw [onTimeOrListed, Option.some.inj hu, Option.some.inj hv, anyF_decode hl]
      intro t z ht
      rw [Option.some.inj hu, Option.some.inj ht])
  have he := allEdges (P := scheduled) (c := F w) hr
    (Q := fun e => e.1 < s.length ∧ e.2 < s.length ∧ s.getD e.1 0 < s.getD e.2 0)
    (scheduled_iff hs)
  simp only [raw, Accept, frameLt_decode hd, frameCountEq_decode hd, frameCountEq_decode hl,
    Option.some.inj hk, hz, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    distinctSlots_iff hs, List.all_eq_true, List.any_eq_true, he, chains_iff hr, and_assoc]
  simp [le_iff_lt_or_eq, eq_comm]

/-! ### Polynomial time -/

private theorem polyArc {r a b : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => arc (r x) (a x) (b x) := by
  unfold arc
  refine polyAnyF ?_ (polyPack ha hb) hr
  exact combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))

private theorem polySplit {r e : Bits → Bits} (hr : IsPolyTime r) (he : IsPolyTime e) :
    IsPolyTime fun x => splitEdge (r x) (e x) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  unfold splitEdge
  refine polyAnyF ?_ (polyPack hr he) hr
  exact combine Bool.and (polyNatEq (ha.comp hf) ((hf.comp ha).comp hf))
    (polyArc (hf.comp hf) (ha.comp ha) ((hf.comp ha).comp ha))

private theorem polyChains {r : Bits → Bits} (hr : IsPolyTime r) :
    IsPolyTime fun x => chains (r x) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hu := hf.comp hf
  have he := hf.comp ha
  have hc : IsPolyTime fun x => compareEdges (F x) (A x) :=
    combine Bool.and (combine Bool.or (polyNotB (polyNatEq (he.comp ha) (ha.comp hf)))
      (polyArc hu (he.comp hf) (ha.comp ha)))
      (combine Bool.or (combine Bool.or (polySplit hu he) (polySplit hu ha))
        (combine (fun a b => a == b) (polyNatEq (he.comp hf) (ha.comp hf))
          (polyNatEq (he.comp ha) (ha.comp ha))))
  unfold chains
  refine polyAllF ?_ hr hr
  exact polyAllF hc (polyPack hf ha) hf

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun y => raw (x y) (w y) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hd := hx.comp hf
  have hr := (hx.comp ha).comp hf
  have hk := (hx.comp ha).comp ha
  have hs := hw.comp hf
  have hl := hw.comp ha
  have hz : IsPolyTime fun y => onTimeOrListed (F y) (F (A y)) (A (A y)) := by
    unfold onTimeOrListed
    refine combine Bool.and (polyNatLt (polyConst ([] : Bits)) (ha.comp ha))
      (combine Bool.or (polyNatLt (ha.comp hf) (ha.comp ha)) ?_)
    exact polyAnyF (P := fun b t => decide (decodeNat b = decodeNat t))
      (polyNatEq hf ha) (ha.comp hf) hf
  have he : IsPolyTime fun y => scheduled (F y) (A y) :=
    combine Bool.and (combine Bool.and (polyFrameLt (ha.comp hf) hf) (polyFrameLt (ha.comp ha) hf))
      (polyNatLt (polyFrameAt (ha.comp hf) hf) (polyFrameAt (ha.comp ha) hf))
  have hn : IsPolyTime fun y => distinctSlots (F (w y)) := by
    unfold distinctSlots
    exact (polyPair (hs.comp (polyBlocks _ _ _)) (polyConst [false, false])).comp
      (FrameCount.isPolyTime_countCheck false)
  have hbound := combine Bool.and (polyNatLt (polyConst ([] : Bits)) hk)
    (combine Bool.or (polyFrameLt hk hd) (polyFrameCountEq hk hd))
  have hslots := combine Bool.and (combine Bool.and hbound (polyFrameCountEq hk hl)) hn
  exact combine Bool.and (combine Bool.and (combine Bool.and hslots (polyAll2 hz hl hs hd))
    (polyAllF he hs hr)) (polyChains hr)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TardyTasksUnitChainsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hlist := polyDecodable_list hn
  have hi := polyDecodable_prod hlist (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have hc := polyDecodable_prod hlist hlist
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have h₁ := polyFirstFrame.comp hbits
  have h₂ := polyAfterFrame.comp hbits
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ h₁) (hc _ h₂)) (polyRaw h₁ h₂))
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP for unit lengths and chains.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem tardyTasksUnitChains_mem_NP :
    tardyTasksUnitChainsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TardyTasksUnitChainsInstance) x with
  | none => simp [tardyTasksUnitChainsDec, hx, verify]
  | some i =>
    simp only [tardyTasksUnitChainsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨s, l, hlen, h⟩ := complete hx hw hf
      refine ⟨bitEncode (s, l), by simpa using hlen, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (raw_iff hx (bitDecode_bitEncode (s, l))).mpr h
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((raw_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
