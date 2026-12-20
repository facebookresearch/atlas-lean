/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Sort

/-!
# Two processors, unit chains and a bound on the number of late jobs

A certificate lists the job count `n`, the indices `0, …, n - 1`, a list covering the late
jobs, and the start times in job order. Checking the index list in lockstep with its shift
makes it possible to quantify over jobs with polynomial-time frame loops. The verifier checks
transitivity, uniqueness of immediate neighbours and processor capacity on triples of jobs.
Precedence forces irreflexivity. All numerical comparisons use decoded values, even for
noncanonical binary inputs.

Replacing each occupied slot by the number of earlier occupied slots preserves strict order
and can only improve completion times. Thus a schedule with arbitrarily large gaps gives a
certificate of quadratic bit length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

open TardyTasksUnitChains (TardyTasksUnitChainsInstance Task deadline Prec ImmediatePredecessor)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Certificate := ℕ × List ℕ × List ℕ × List ℕ

/-! ### The conditions on a schedule -/

private def triple (i : TardyTasksUnitChainsInstance) (σ : Task i → ℕ) (a b c : Task i) : Prop :=
  (Prec i a b → σ a < σ b) ∧
  (Prec i a b → Prec i b c → Prec i a c) ∧
  (ImmediatePredecessor i b a → ImmediatePredecessor i c a → b = c) ∧
  (ImmediatePredecessor i a b → ImmediatePredecessor i a c → b = c) ∧
  (σ a = σ b → σ a = σ c → a = b ∨ a = c ∨ b = c)

private def late (i : TardyTasksUnitChainsInstance) (σ : Task i → ℕ) : Finset (Task i) :=
  Finset.univ.filter fun t => deadline i t < σ t + 1

private def valid (i : TardyTasksUnitChainsInstance) (σ : Task i → ℕ) (l : List ℕ) : Prop :=
  (∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length) ∧
  l.length ≤ i.2.2 ∧ (∀ a, σ a < deadline i a ∨ a.val ∈ l) ∧
  ∀ a b c, triple i σ a b c

private theorem valid_sound {i : TardyTasksUnitChainsInstance} {σ : Task i → ℕ} {l : List ℕ}
    (h : valid i σ l) : WellFormed i ∧ TwoProcessorUnitChainsLateJobsFeasible i := by
  obtain ⟨he, hl, hd, ht⟩ := h
  have hp (a b : Task i) := (ht a b b).1
  have ho : IsStrictOrder (Task i) (Prec i) :=
    { irrefl := fun a ha => lt_irrefl _ (hp a a ha)
      trans := fun a b c => (ht a b c).2.1 }
  refine ⟨⟨he, ho,
    fun a b c => (ht a b c).2.2.1, fun a b c => (ht a b c).2.2.2.1⟩,
    σ, fun u => ?_, hp, ?_⟩
  · by_contra! hcard
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exact (ht a b c).2.2.2.2 (ha.trans hb.symm) (ha.trans hc.symm) |>.elim hab
      (Or.elim · hac hbc)
  · change (late i σ).card ≤ _
    rw [← Finset.card_image_of_injective _ (Fin.val_injective (n := i.1.length))]
    refine (Finset.card_le_card ?_).trans ((List.toFinset_card_le l).trans hl)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr ((hd a).resolve_left (by
      have := (Finset.mem_filter.mp ha).2
      omega))

private theorem valid_complete {i : TardyTasksUnitChainsInstance} (h : WellFormed i)
    (hf : TwoProcessorUnitChainsLateJobsFeasible i) :
    ∃ (τ : Task i → ℕ) (l : List ℕ), valid i τ l ∧ (∀ a, τ a < i.1.length) ∧
      l.length ≤ i.1.length ∧ ∀ x ∈ l, x < i.1.length := by
  obtain ⟨σ, hcap, hp, hd⟩ := hf
  let slots := Finset.univ.image σ
  let before := fun a => slots.filter fun u => u < σ a
  let τ := fun a => (before a).card
  have hmem (a : Task i) : σ a ∈ slots := Finset.mem_image_of_mem σ (Finset.mem_univ a)
  have hbound (a : Task i) : τ a < i.1.length := by
    have hs : before a ⊂ slots := ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (hmem a))).2⟩
    exact (Finset.card_lt_card hs).trans_le
      (Finset.card_image_le.trans (by simp [TardyTasksUnitChains.Task]))
  have hle (a : Task i) : τ a ≤ σ a := by
    have hs : before a ⊆ Finset.range (σ a) := fun _ hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    simpa using Finset.card_le_card hs
  have hlt (a b : Task i) (hab : σ a < σ b) : τ a < τ b := by
    apply Finset.card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · obtain ⟨hu, hua⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu, hua.trans hab⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hmem a, hab⟩))).2
  have heq (a b : Task i) (hab : τ a = τ b) : σ a = σ b :=
    le_antisymm (le_of_not_gt fun hba => (hlt b a hba).ne hab.symm)
      (le_of_not_gt fun hab' => (hlt a b hab').ne hab)
  refine ⟨τ, (late i σ).toList.map Fin.val, ⟨h.1, by simpa [late] using hd, ?_, ?_⟩,
    hbound, ?_, ?_⟩
  · intro a
    by_cases ha : τ a < deadline i a
    · exact Or.inl ha
    · refine Or.inr (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hle a; omega⟩
  · intro a b c
    refine ⟨fun hab => hlt a b (hp a b hab), h.2.1.trans a b c, h.2.2.1 a b c,
      h.2.2.2 a b c, fun hab hac => ?_⟩
    by_contra! hne
    apply (not_lt.mpr (hcap (σ a)))
    exact Finset.two_lt_card_iff.mpr ⟨a, b, c, by simp, by simp [heq a b hab],
      by simp [heq a c hac], hne⟩
  · simpa [TardyTasksUnitChains.Task] using Finset.card_le_univ (late i σ)
  · intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact a.isLt

/-! ### Iteration over the job indices -/

private def ordered (N J : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] J (afterFrame (J ++ delimit N))

private theorem ordered_iff {J : Bits} {js : List ℕ} (hj : bitDecode J = some js) (N : Bits) :
    ordered N J = true ↔ (js ++ [decodeNat N]).Pairwise (· < ·) := by
  rw [decode_list_nat] at hj
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hj
  rw [blocks_decode_sound hb, ordered, ← List.isChain_iff_pairwise]
  have shift : afterFrame ((bs.map delimit).flatten ++ delimit N) =
      ((bs ++ [N]).tail.map delimit).flatten := by
    cases bs with
    | nil => simpa using afterFrame_delimit N []
    | cons => simp
  rw [shift, all2_frames]
  clear hb hj shift
  induction bs with
  | nil => simp
  | cons a bs ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.cons_append, List.tail_cons, List.length_cons, List.length_append,
        List.length_nil, List.zip_cons_cons, List.all_cons, List.map_cons, Bool.and_eq_true,
        decide_eq_true_eq, List.isChain_cons_cons, true_and] at ih ⊢
      exact and_congr_right fun _ => ih

private def jobs (J : Bits) (p : Bits → Bool) : Bool := allF (fun _ => p) [] J

private theorem jobs_iff {n : ℕ} {J : Bits} {js : List ℕ} (hj : bitDecode J = some js)
    (hr : ∀ j, j ∈ js ↔ j < n) {p : Bits → Bool} {Q : Fin n → Prop}
    (h : ∀ (a : Fin n) b, decodeNat b = a.val → (p b = true ↔ Q a)) :
    jobs J p = true ↔ ∀ a, Q a := by
  rw [decode_list_nat] at hj
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hj
  simp only [jobs, allF, hb, List.all_eq_true]
  constructor
  · intro hp a
    obtain ⟨b, hm, he⟩ := List.mem_map.mp ((hr _).mpr a.isLt)
    exact (h a b he).mp (hp b hm)
  · intro hq b hm
    have hlt := (hr _).mp (List.mem_map_of_mem (f := decodeNat) hm)
    exact (h ⟨_, hlt⟩ b rfl).mpr (hq _)

/-! ### The verifier on raw bit strings -/

private def edge (E a b : Bits) : Bool :=
  anyF (fun k e => decide (decodeNat (firstFrame e) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame k))) (delimit a ++ b) E

private def immediate (J E a b : Bits) : Bool :=
  edge E a b && jobs J fun c => !(edge E a c && edge E c b)

private def atSlot (S a : Bits) : ℕ := decodeNat (frameAt a S)

private def checkTriple (J E S a b c : Bits) : Bool :=
  (!edge E a b || decide (atSlot S a < atSlot S b)) &&
  (!(edge E a b && edge E b c) || edge E a c) &&
  (!(immediate J E b a && immediate J E c a) || decide (decodeNat b = decodeNat c)) &&
  (!(immediate J E a b && immediate J E a c) || decide (decodeNat b = decodeNat c)) &&
  (!(decide (atSlot S a = atSlot S b) && decide (atSlot S a = atSlot S c)) ||
    (decide (decodeNat a = decodeNat b) || decide (decodeNat a = decodeNat c) ||
      decide (decodeNat b = decodeNat c)))

private def check (D E K N J L S : Bits) : Bool :=
  frameCountEq N D && frameCountEq N J && frameCountEq N S && ordered N J &&
  allF (fun d e => frameLt (firstFrame e) d && frameLt (afterFrame e) d) D E &&
  !frameLt K L &&
  jobs J (fun a => decide (atSlot S a < atSlot D a) ||
    anyF (fun x t => decide (decodeNat t = decodeNat x)) a L) &&
  jobs J fun a => jobs J fun b => jobs J fun c => checkTriple J E S a b c

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := TardyTasksUnitChainsInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    check (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))

private theorem edge_iff {i : TardyTasksUnitChainsInstance} {E a b : Bits}
    (he : bitDecode E = some i.2.1) {u v : Task i}
    (ha : decodeNat a = u.val) (hb : decodeNat b = v.val) : edge E a b = true ↔ Prec i u v := by
  rw [edge, anyF_decode he (Q := fun e => decide (e.1 = u.val) && decide (e.2 = v.val))]
  · simp [List.any_eq_true, Prec]
  · intro e p hp
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    simp only [firstFrame_delimit, afterFrame_delimit, ha, hb,
      Option.some.inj h₁, Option.some.inj h₂]

private theorem immediate_iff {i : TardyTasksUnitChainsInstance} {J E a b : Bits} {js : List ℕ}
    (hj : bitDecode J = some js) (hr : ∀ j, j ∈ js ↔ j < i.1.length)
    (he : bitDecode E = some i.2.1) {u v : Task i}
    (ha : decodeNat a = u.val) (hb : decodeNat b = v.val) :
    immediate J E a b = true ↔ ImmediatePredecessor i u v := by
  rw [immediate, Bool.and_eq_true, edge_iff he ha hb, ImmediatePredecessor]
  refine and_congr_right fun _ => jobs_iff hj hr ?_
  intro t c hc
  simp only [Bool.not_eq_true', Bool.eq_false_iff, Ne, Bool.and_eq_true,
    edge_iff he ha hc, edge_iff he hc hb]

private theorem atSlot_eq {S a : Bits} {s : List ℕ} (hs : bitDecode S = some s)
    {t : ℕ} (ha : decodeNat a = t) (ht : t < s.length) : atSlot S a = s.getD t 0 := by
  subst t
  rw [atSlot, List.getD_eq_getElem _ _ ht]
  exact Option.some.inj (frameAt_decode hs ht)

private theorem checkTriple_iff {i : TardyTasksUnitChainsInstance} {J E S a b c : Bits}
    {js s : List ℕ} (hj : bitDecode J = some js) (hr : ∀ j, j ∈ js ↔ j < i.1.length)
    (he : bitDecode E = some i.2.1) (hs : bitDecode S = some s) (hlen : s.length = i.1.length)
    {u v t : Task i} (ha : decodeNat a = u.val) (hb : decodeNat b = v.val)
    (hc : decodeNat c = t.val) : checkTriple J E S a b c = true ↔
      triple i (fun j => s.getD j.val 0) u v t := by
  have hlt (j : Task i) : j.val < s.length := hlen.symm ▸ j.isLt
  simp only [checkTriple, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, Ne, decide_eq_true_eq, immediate_iff hj hr he ha hb,
    immediate_iff hj hr he ha hc, immediate_iff hj hr he hb ha, immediate_iff hj hr he hc ha,
    edge_iff he ha hb, edge_iff he hb hc, edge_iff he ha hc, atSlot_eq hs ha (hlt u),
    atSlot_eq hs hb (hlt v), atSlot_eq hs hc (hlt t), ha, hb, hc, Fin.val_inj, triple,
    ← imp_iff_not_or, and_imp, and_assoc, or_assoc]

private theorem indices_cover {js : List ℕ} {n : ℕ} (hlen : js.length = n)
    (ho : (js ++ [n]).Pairwise (· < ·)) : ∀ j, j ∈ js ↔ j < n := by
  obtain ⟨hp, _, hb⟩ := List.pairwise_append.mp ho
  have he : js.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun j hj => Finset.mem_range.mpr (hb j (List.mem_toFinset.mp hj) n (by simp))
    · rw [Finset.card_range, List.toFinset_card_of_nodup hp.nodup, hlen]
  intro j
  rw [← List.mem_toFinset, he, Finset.mem_range]

private theorem check_iff {i : TardyTasksUnitChainsInstance} {D E K N J L S : Bits}
    {js l s : List ℕ} (hd : bitDecode D = some i.1) (he : bitDecode E = some i.2.1)
    (hk : decodeNat K = i.2.2) (hj : bitDecode J = some js) (hl : bitDecode L = some l)
    (hs : bitDecode S = some s) : check D E K N J L S = true ↔
      i.1.length = decodeNat N ∧ js.length = decodeNat N ∧ s.length = decodeNat N ∧
      (js ++ [decodeNat N]).Pairwise (· < ·) ∧ valid i (fun a => s.getD a.val 0) l := by
  have hedge : allF (fun d e => frameLt (firstFrame e) d && frameLt (afterFrame e) d) D E =
      (i.2.1.all fun p => decide (p.1 < i.1.length) && decide (p.2 < i.1.length)) := by
    refine allF_decode he ?_
    intro e p hp
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    rw [frameLt_decode hd, frameLt_decode hd, Option.some.inj h₁, Option.some.inj h₂]
  simp only [check, Bool.and_eq_true, frameCountEq_decode hd, frameCountEq_decode hj,
    frameCountEq_decode hs, ordered_iff hj, hedge, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', frameLt_decode hl, hk, decide_eq_false_iff_not, not_lt, and_assoc, valid]
  refine and_congr_right fun hn => and_congr_right fun hjs => and_congr_right fun hss =>
    and_congr_right fun ho => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hr : ∀ j, j ∈ js ↔ j < i.1.length := hn.symm ▸ indices_cover hjs ho
  have hlen := hss.trans hn.symm
  apply and_congr
  · refine jobs_iff hj hr ?_
    intro u a ha
    rw [Bool.or_eq_true, decide_eq_true_eq, atSlot_eq hs ha (by rw [hlen]; exact u.isLt),
      atSlot_eq hd ha u.isLt, List.getD_eq_getElem _ _ u.isLt,
      anyF_decode hl (Q := fun t => decide (t = u.val))]
    · simp [deadline]
    · intro t x hx
      rw [Option.some.inj hx, ha]
  · refine jobs_iff hj hr fun u a ha => jobs_iff hj hr fun v b hb => jobs_iff hj hr fun t c hc => ?_
    exact checkTriple_iff hj hr he hs hlen ha hb hc

/-! ### Polynomial time on the actual encoding -/

private theorem polyJobs {J : Bits → Bits} {p : Bits → Bits → Bool} (hj : IsPolyTime J)
    (hp : IsPolyTime fun x => p (firstFrame x) (afterFrame x)) :
    IsPolyTime fun x => jobs (J x) (p x) := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have he : (fun x => jobs (J x) (p x)) = fun x => allF p x (J x) := by
    funext x
    unfold jobs allF
    cases undelimitBlocks (J x) <;> rfl
  rw [he]
  exact polyAllF hp hid hj

private theorem polyEdge {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => edge (E x) (a x) (b x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold edge
  apply polyAnyF _ (polyPack ha hb) he
  exact combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g))

private theorem polyImmediate {J E a b : Bits → Bits} (hj : IsPolyTime J) (he : IsPolyTime E)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => immediate (J x) (E x) (a x) (b x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold immediate
  refine combine Bool.and (polyEdge he ha hb) (polyJobs hj ?_)
  exact polyNotB (combine Bool.and (polyEdge (f.comp he) (f.comp ha) g)
    (polyEdge (f.comp he) g (f.comp hb)))

private theorem polyTriple {J E S a b c : Bits → Bits} (hj : IsPolyTime J) (he : IsPolyTime E)
    (hs : IsPolyTime S) (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun x => checkTriple (J x) (E x) (S x) (a x) (b x) (c x) := by
  have hu := polyFrameAt ha hs
  have hv := polyFrameAt hb hs
  have ht := polyFrameAt hc hs
  have hab := polyEdge he ha hb
  have h₁ := combine Bool.or (polyNotB hab) (polyNatLt hu hv)
  have h₂ := combine Bool.or (polyNotB (combine Bool.and hab (polyEdge he hb hc)))
    (polyEdge he ha hc)
  have h₃ := combine Bool.or (polyNotB (combine Bool.and (polyImmediate hj he hb ha)
    (polyImmediate hj he hc ha))) (polyNatEq hb hc)
  have h₄ := combine Bool.or (polyNotB (combine Bool.and (polyImmediate hj he ha hb)
    (polyImmediate hj he ha hc))) (polyNatEq hb hc)
  have h₅ := combine Bool.or (polyNotB (combine Bool.and (polyNatEq hu hv) (polyNatEq hu ht)))
    (combine Bool.or (combine Bool.or (polyNatEq ha hb) (polyNatEq ha hc)) (polyNatEq hb hc))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅

private theorem polyCheck {D E K N J L S : Bits → Bits} (hd : IsPolyTime D) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hn : IsPolyTime N) (hj : IsPolyTime J) (hl : IsPolyTime L)
    (hs : IsPolyTime S) : IsPolyTime fun x => check (D x) (E x) (K x) (N x) (J x) (L x) (S x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have ho : IsPolyTime fun x => ordered (N x) (J x) := by
    unfold ordered
    apply polyAll2 _ (polyConst []) hj ((polyAppend hj (hn.comp polyDelimit)).comp g)
    exact polyNatLt (g.comp f) (g.comp g)
  have hb := polyAllF (P := fun d e => frameLt (firstFrame e) d && frameLt (afterFrame e) d)
    (combine Bool.and (polyFrameLt (g.comp f) f) (polyFrameLt (g.comp g) f)) hd he
  have h₁ := combine Bool.and (combine Bool.and (polyFrameCountEq hn hd) (polyFrameCountEq hn hj))
    (polyFrameCountEq hn hs)
  have h₂ := combine Bool.and (combine Bool.and (combine Bool.and h₁ ho) hb)
    (polyNotB (polyFrameLt hk hl))
  unfold check
  refine combine Bool.and (combine Bool.and h₂ (polyJobs hj ?_)) (polyJobs hj ?_)
  · exact combine Bool.or (polyNatLt (polyFrameAt g (f.comp hs)) (polyFrameAt g (f.comp hd)))
      (polyAnyF (P := fun x t => decide (decodeNat t = decodeNat x)) (polyNatEq g f) g (f.comp hl))
  · refine polyJobs (f.comp hj) (polyJobs (f.comp (f.comp hj)) ?_)
    have fff := (f.comp f).comp f
    exact polyTriple (fff.comp hj) (fff.comp he) (fff.comp hs) ((f.comp f).comp g) (f.comp g) g

private theorem polyVerify : IsPolyTime verify := by
  have hnat := polyDecodable_nat
  have hlist := polyDecodable_list hnat
  have hi : PolyDecodable TardyTasksUnitChainsInstance := polyDecodable_prod hlist
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hnat hnat)) hnat)
  have hw : PolyDecodable Certificate := polyDecodable_prod hnat
    (polyDecodable_prod hlist (polyDecodable_prod hlist hlist))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp hu
  have w := g.comp hu
  have r := (w.comp g).comp g
  have hc := polyCheck (x.comp f) ((x.comp g).comp f) ((x.comp g).comp g) (w.comp f)
    ((w.comp g).comp f) (r.comp f) (r.comp g)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hw _ w)) hc) ?_
  rintro ⟨u, v⟩
  have h : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate bound and the decision problem -/

private theorem verify_iff {x w : Bits} {i : TardyTasksUnitChainsInstance} {n : ℕ}
    {js l s : List ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some (n, js, l, s)) :
    verify (x, w) = true ↔ i.1.length = n ∧ js.length = n ∧ s.length = n ∧
      (js ++ [n]).Pairwise (· < ·) ∧ valid i (fun a => s.getD a.val 0) l := by
  obtain ⟨hd, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  obtain ⟨hn, hw'⟩ := decode_pair_fields hw
  obtain ⟨hj, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hl, hs⟩ := decode_pair_fields hw''
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and,
    check_iff (i := i) hd he (Option.some.inj hk) hj hl hs, Option.some.inj hn]

private theorem certificate_length {x : Bits} {i : TardyTasksUnitChainsInstance}
    (hx : bitDecode x = some i) {τ : Task i → ℕ} {l : List ℕ}
    (ht : ∀ a, τ a < i.1.length) (hl : l.length ≤ i.1.length)
    (hb : ∀ j ∈ l, j < i.1.length) :
    (bitEncode (i.1.length, List.range i.1.length, l, List.ofFn τ)).length ≤
      10 * (x.length + 1) ^ 2 := by
  let n := i.1.length
  have hn : n ≤ x.length := decoded_fst_list_length_le hx
  have hsize : n.size ≤ x.length := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have hlist (ys : List ℕ) (hy : ys.length ≤ n) (h : ∀ y ∈ ys, y < n) :
      (bitEncode ys).length ≤ x.length * (2 * x.length + 1) :=
    (list_nat_encode_length_le ys x.length fun y hm =>
      (Nat.size_le_size (h y hm).le).trans hsize).trans (Nat.mul_le_mul_right _ (hy.trans hn))
  have hj := hlist (List.range n) (by simp) fun _ hm => List.mem_range.mp hm
  have hlate := hlist l hl hb
  have hs := hlist (List.ofFn τ) (by simp [n]) fun y hy => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hy
    exact ht a
  change (delimit (bitEncode n) ++ (delimit (bitEncode (List.range n)) ++
    (delimit (bitEncode l) ++ bitEncode (List.ofFn τ)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i` belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitChainsLateJobs_mem_NP :
    twoProcessorUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TardyTasksUnitChainsInstance) x with
  | none => simp [twoProcessorUnitChainsLateJobsDec, hx, verify]
  | some i =>
    simp only [twoProcessorUnitChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨τ, l, hv, ht, hl, hb⟩ := valid_complete hw hf
      refine ⟨bitEncode (i.1.length, List.range i.1.length, l, List.ofFn τ), ?_, ?_⟩
      · simpa using certificate_length hx ht hl hb
      · rw [verify_iff hx (bitDecode_bitEncode _)]
        refine ⟨rfl, List.length_range, List.length_ofFn, ?_, ?_⟩
        · rw [← List.range_succ]
          exact List.pairwise_lt_range
        · have he : (fun a : Task i => (List.ofFn τ).getD a.val 0) = τ := by
            funext a
            rw [List.getD_eq_getElem _ _ (by simp)]
            simp
          rw [he]
          exact hv
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨n, js, l, s⟩ := c
        exact valid_sound ((verify_iff hx hw).mp hv).2.2.2.2

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs
