/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn

/-!
# PRECEDENCE CONSTRAINED SCHEDULING with deadline three belongs to NP

The certificate has a counter followed by one frame per task, in task order. The only allowed
slot payloads are `[]`, `[true]` and `[false]`. These decode to `0`, `1` and `2` respectively,
so equal start times are exactly equal payloads. Since tasks have unit length, the frame
multiplicity test counts the tasks running at a given time. When the processor count `m` is
smaller than the number of tasks, we check that the counter has length `m` and use it to bound
multiplicities. Otherwise capacity is automatic, so no long unary counter is needed.

The verifier compares the two start times on each listed edge, ruling out loops. It also checks
that each pair of composable edges has its composite in the list. All comparisons of instance
fields use decoded numbers, even when the input uses different representations of the same number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Tests on raw frames -/

-- The context contains two edges. Does the candidate join the first source to the second target?
private def composite (c r : Bits) : Bool :=
  decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (firstFrame r)) &&
    decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame r))

-- The context contains the edge list and its selected first edge.
private def closes (c q : Bits) : Bool :=
  !decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame q)) ||
    anyF composite (delimit (afterFrame c) ++ q) (firstFrame c)

private def transitiveEdges (e : Bits) : Bool :=
  allF (fun l p => allF closes (delimit l ++ p) l) e e

private def increasing (s p : Bits) : Bool :=
  frameLt (firstFrame p) s && frameLt (afterFrame p) s &&
    decide (decodeNat (frameAt (firstFrame p) s) < decodeNat (frameAt (afterFrame p) s))

-- Each bit of the counter becomes one empty frame.
private def zeros : Bits → Bits := scan (fun _ _ => ((), [false])) (fun _ => []) ()

private def capacity (m u s : Bits) : Bool :=
  !frameLt m s || (frameCountEq m (zeros u) && FrameCount.countCheck false s (delimit [] ++ u))

private def check (x u s : Bits) : Bool :=
  let lengths := firstFrame x
  let m := firstFrame (afterFrame x)
  let edges := firstFrame (afterFrame (afterFrame x))
  let d := afterFrame (afterFrame (afterFrame x))
  allF (fun _ p => decide (decodeNat p = 1)) [] lengths &&
    decide (0 < decodeNat m) && decide (decodeNat d = 3) &&
    all2 (fun _ _ _ => true) [] lengths s && allF (fun _ p => p.tail.isEmpty) [] s &&
    capacity m u s && allF increasing s edges && transitiveEdges edges

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PrecedenceConstrainedSchedulingInstance) q.1).isSome &&
    check q.1 (firstFrame q.2) (afterFrame q.2)

/-! ### Polynomial time -/

private theorem polyTransitiveEdges {e : Bits → Bits} (he : IsPolyTime e) :
    IsPolyTime fun z => transitiveEdges (e z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h₁ : IsPolyTime fun z => composite (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatEq ((f.comp f).comp f) (a.comp f))
      (polyNatEq ((f.comp a).comp a) (a.comp a))
  have h₂ : IsPolyTime fun z => closes (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyNatEq ((f.comp a).comp a) (a.comp f)))
      (polyAnyF h₁ (polyPack (f.comp a) a) (f.comp f))
  exact polyAllF (P := fun l p => allF closes (delimit l ++ p) l)
    (polyAllF h₂ (polyPack f a) f) he he

private theorem polyCheck {x u s : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hs : IsPolyTime s) : IsPolyTime fun z => check (x z) (u z) (s z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hl := hx.comp f
  have hm := (hx.comp a).comp f
  have he := ((hx.comp a).comp a).comp f
  have hd := ((hx.comp a).comp a).comp a
  have h₀ := polyConst []
  have h₁ := polyAllF (P := fun _ p => decide (decodeNat p = 1))
    (polyNatEq a (polyConst [true])) h₀ hl
  have h₂ := polyNatLt h₀ hm
  have h₃ := polyNatEq hd (polyConst [true, true])
  have h₄ := polyAll2 (P := fun _ _ _ => true) (polyNatEq h₀ h₀) h₀ hl hs
  have h₅ := polyAllF (P := fun _ p => p.tail.isEmpty) ((a.comp polyTail).comp polyIsEmpty) h₀ hs
  have hz : IsPolyTime zeros := polyScan _ _ _
  have hcount := (polyPair hs (polyPack h₀ hu)).comp (FrameCount.isPolyTime_countCheck false)
  have h₆ := combine Bool.or (polyNotB (polyFrameLt hm hs))
    (combine Bool.and (polyFrameCountEq hm (hu.comp hz)) hcount)
  have hi : IsPolyTime fun z => increasing (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.and (polyFrameLt (a.comp f) f) (polyFrameLt (a.comp a) f))
      (polyNatLt (polyFrameAt (a.comp f) f) (polyFrameAt (a.comp a) f))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅) h₆) (polyAllF hi hs he))
    (polyTransitiveEdges he)

private theorem polyVerify : IsPolyTime verify := by
  have hdec : PolyDecodable PrecedenceConstrainedSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat))
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp unframe
  have hw := polyAfterFrame.comp unframe
  refine polyFromRaw (combine Bool.and (hdec _ hx)
    (polyCheck hx (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))) ?_
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Reading the tests -/

private theorem allDecoded {α : Type} [BitstringEncoding α] {l : List α} {x c : Bits}
    {P : Bits → Bits → Bool} {Q : α → Prop} (h : bitDecode x = some l)
    (hp : ∀ b v, bitDecode b = some v → (P c b = true ↔ Q v)) :
    allF P c x = true ↔ ∀ v ∈ l, Q v := by
  classical
  rw [allF_decode (Q := fun v => decide (Q v)) h]
  · simp
  · intro b v hv
    exact Bool.eq_iff_iff.mpr (by simp [hp b v hv])

private theorem transitiveEdges_iff {e : Bits} {E : List (ℕ × ℕ)} (h : bitDecode e = some E) :
    transitiveEdges e = true ↔ ∀ p ∈ E, ∀ q ∈ E, p.2 = q.1 → (p.1, q.2) ∈ E := by
  refine allDecoded h fun p ⟨a, b⟩ hp => allDecoded h fun q ⟨c, d⟩ hq => ?_
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  have hex : anyF composite (delimit p ++ q) e = E.any fun r => decide ((a, d) = r) := by
    refine anyF_decode h fun r ⟨i, j⟩ hr => ?_
    obtain ⟨hi, hj⟩ := decode_pair_fields hr
    simp [composite, Option.some.inj ha, Option.some.inj hd, Option.some.inj hi,
      Option.some.inj hj]
  simp [closes, Option.some.inj hb, Option.some.inj hc, hex, imp_iff_not_or]

private theorem zeros_decode (u : Bits) :
    undelimitBlocks (zeros u) = some (List.replicate u.length []) := by
  have h : zeros u = ((List.replicate u.length []).map delimit).flatten := by
    induction u with
    | nil => rfl
    | cons b u ih => simpa [zeros, scan, List.replicate_succ, delimit] using ih
  rw [h, undelimitBlocks_flatten_delimit]

private theorem capacity_iff {s : Bits} {S : List Bits} (hs : undelimitBlocks s = some S)
    (m u : Bits) : capacity m u s = true ↔
      S.length ≤ decodeNat m ∨ (u.length = decodeNat m ∧ ∀ b ∈ S, S.count b ≤ decodeNat m) := by
  simp only [capacity, frameLt, frameCountEq, FrameCount.countCheck, hs, zeros_decode,
    List.length_replicate, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.length_append, length_delimit, List.length_nil]
  refine or_congr Iff.rfl (and_congr_right fun hu => ?_)
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  omega

private def valid (i : PrecedenceConstrainedSchedulingInstance) (u : Bits) (S : List Bits) : Prop :=
  (∀ l ∈ i.1, l = 1) ∧ 0 < i.2.1 ∧ i.2.2.2 = 3 ∧ i.1.length = S.length ∧
    (∀ b ∈ S, b.tail = []) ∧
    (S.length ≤ i.2.1 ∨ (u.length = i.2.1 ∧ ∀ b ∈ S, S.count b ≤ i.2.1)) ∧
    (∀ p ∈ i.2.2.1, p.1 < S.length ∧ p.2 < S.length ∧
      decodeNat (S.getD p.1 []) < decodeNat (S.getD p.2 [])) ∧
    ∀ p ∈ i.2.2.1, ∀ q ∈ i.2.2.1, p.2 = q.1 → (p.1, q.2) ∈ i.2.2.1

private theorem check_iff {x s : Bits} {i : PrecedenceConstrainedSchedulingInstance}
    {S : List Bits} (hx : bitDecode x = some i) (hs : undelimitBlocks s = some S) (u : Bits) :
    check x u s = true ↔ valid i u S := by
  obtain ⟨L, m, E, d⟩ := i
  obtain ⟨hl, hr⟩ := decode_pair_fields hx
  obtain ⟨hm, hr'⟩ := decode_pair_fields hr
  obtain ⟨he, hd⟩ := decode_pair_fields hr'
  have hunit : allF (fun _ p => decide (decodeNat p = 1)) [] (firstFrame x) = true ↔
      ∀ l ∈ L, l = 1 := by
    refine allDecoded hl fun b l hb => ?_
    simp [Option.some.inj hb]
  have hlen : all2 (fun _ _ _ => true) [] (firstFrame x) s = true ↔ L.length = S.length := by
    change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = some L at hl
    obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp hl
    simp [all2, hb, hs, length_eq_of_mapM_eq_some bitDecode hbs]
  have hinc : allF increasing s (firstFrame (afterFrame (afterFrame x))) = true ↔
      ∀ p ∈ E, p.1 < S.length ∧ p.2 < S.length ∧
        decodeNat (S.getD p.1 []) < decodeNat (S.getD p.2 []) := by
    refine allDecoded he fun p ⟨a, b⟩ hp => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp [increasing, frameLt, frameAt, hs, Option.some.inj ha, Option.some.inj hb, and_assoc]
  have hshort : allF (fun _ p => p.tail.isEmpty) [] s = true ↔ ∀ b ∈ S, b.tail = [] := by
    simp [allF, hs]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hunit, hlen, hshort, capacity_iff hs,
    hinc, transitiveEdges_iff he, Option.some.inj hm, Option.some.inj hd, and_assoc, valid]

/-! ### Schedules and certificates -/

private def slot : ℕ → Bits
  | 0 => []
  | 1 => [true]
  | _ => [false]

private theorem slot_spec {n : ℕ} (h : n < 3) : decodeNat (slot n) = n ∧ (slot n).tail = [] := by
  match n with
  | 0 | 1 | 2 => decide
  | _ + 3 => omega

private theorem short_spec {b : Bits} (h : b.tail = []) :
    decodeNat b < 3 ∧ slot (decodeNat b) = b := by
  match b with
  | [] | [true] | [false] => decide
  | _ :: _ :: _ => contradiction

-- For unit tasks, running at `t` is the same as starting at `t`.
private theorem running_count {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ) (t : ℕ) :
    (running i σ t).card = (List.ofFn σ).count t := by
  rw [List.count_ofFn]
  congr 1
  ext a
  have ha : taskLength i a = 1 := hl _ (List.get_mem _ a)
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, ha]
  omega

private theorem slot_count {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ) (hσ : ∀ a, σ a < 3) {b : Bits}
    (hb : b.tail = []) :
    (List.ofFn (fun a => slot (σ a))).count b = (running i σ (decodeNat b)).card := by
  rw [running_count hl, List.count_ofFn, List.count, List.countP_ofFn]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
  constructor
  · intro h
    rw [← h, (slot_spec (hσ a)).1]
  · intro h
    rw [h, (short_spec hb).2]

private theorem sound {i : PrecedenceConstrainedSchedulingInstance} {u : Bits} {S : List Bits}
    (h : valid i u S) : WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨hl, hm, hd, hn, hshort, hc, hp, ht⟩ := h
  let σ : Task i → ℕ := fun a => decodeNat (S.getD a.val [])
  have hmem (a : Task i) : S.getD a.val [] ∈ S := by
    rw [List.getD_eq_getElem _ _ (hn ▸ a.isLt)]
    exact List.getElem_mem _
  have hσ (a : Task i) : σ a < 3 := (short_spec (hshort _ (hmem a))).1
  have hrep : List.ofFn (fun a => slot (σ a)) = S := by
    refine List.ext_getElem (by simpa using hn) fun j hj hj' => ?_
    rw [List.getElem_ofFn, (short_spec (hshort _ (hmem ⟨j, by omega⟩))).2]
    exact List.getD_eq_getElem _ _ hj'
  have hlt (a b : Task i) (hab : Prec i a b) : σ a < σ b := (hp (a.val, b.val) hab).2.2
  have order : IsStrictOrder (Task i) (Prec i) := {
    irrefl := fun a ha => lt_irrefl _ (hlt a a ha)
    trans := fun a b c hab hbc => ht (a.val, b.val) hab (b.val, c.val) hbc rfl }
  have hunit (a : Task i) : taskLength i a = 1 := hl _ (List.get_mem _ a)
  refine ⟨⟨⟨hl, hm, fun p h => hn.symm ▸ ⟨(hp p h).1, (hp p h).2.1⟩, order,
    by omega⟩, hd⟩, σ, fun t => ?_, fun a => ?_, fun a b hab => ?_⟩
  · by_cases ht : t < 3
    · have hcnt := slot_count hl σ hσ (slot_spec ht).2
      rw [hrep, (slot_spec ht).1] at hcnt
      rw [← hcnt]
      rcases hc with h | ⟨-, h⟩
      · exact List.count_le_length.trans h
      by_cases hmem : slot t ∈ S
      · exact h _ hmem
      · simp [List.count_eq_zero_of_not_mem hmem]
    · rw [running_count hl, List.count_eq_zero_of_not_mem]
      · exact Nat.zero_le _
      · rintro h
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
        exact ht (hσ a)
  · rw [hd, hunit]
    exact hσ a
  · rw [hunit]
    exact hlt a b hab

private theorem complete {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingFeasible i) :
    ∃ u S, u.length ≤ i.1.length ∧ valid i u S := by
  obtain ⟨⟨hl, hm, he, ho, -⟩, hd⟩ := hw
  obtain ⟨σ, hc, hdue, hp⟩ := hf
  have hunit (a : Task i) : taskLength i a = 1 := hl _ (List.get_mem _ a)
  have hσ (a : Task i) : σ a < 3 := by
    simpa only [hunit, hd, Nat.succ_le_iff] using hdue a
  let S := List.ofFn fun a => slot (σ a)
  have hn : S.length = i.1.length := List.length_ofFn
  have hshort (b : Bits) (hb : b ∈ S) : b.tail = [] := by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
    exact (slot_spec (hσ a)).2
  have hread (a : Task i) : decodeNat (S.getD a.val []) = σ a := by
    rw [List.getD_eq_getElem _ _ (by rw [hn]; exact a.isLt), List.getElem_ofFn]
    exact (slot_spec (hσ a)).1
  refine ⟨List.replicate (min i.2.1 i.1.length) false, S, by simp, hl, hm, hd, hn.symm,
    hshort, ?_, ?_, ?_⟩
  · by_cases h : S.length ≤ i.2.1
    · exact Or.inl h
    refine Or.inr ⟨by rw [List.length_replicate, min_eq_left (by omega)], fun b hb => ?_⟩
    exact (slot_count hl σ hσ (hshort b hb)).trans_le (hc _)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := he _ hab
    refine ⟨hn.symm ▸ ha, hn.symm ▸ hb, ?_⟩
    have h := hp ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [hunit] at h
    rw [hread ⟨a, ha⟩, hread ⟨b, hb⟩]
    exact h
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd (hbc : b = c)
    subst c
    exact ho.trans ⟨a, (he _ hab).1⟩ ⟨b, (he _ hab).2⟩ ⟨d, (he _ hcd).2⟩ hab hcd

private theorem length_slots (S : List Bits) (h : ∀ b ∈ S, b.tail = []) :
    (S.map delimit).flatten.length ≤ 3 * S.length := by
  induction S with
  | nil => simp
  | cons b S ih =>
    have hb := congrArg List.length (h b List.mem_cons_self)
    simp only [List.length_tail, List.length_nil] at hb
    specialize ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons]
    omega

/-- **PRECEDENCE CONSTRAINED SCHEDULING (deadline 3) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSchedulingDeadlineThree_mem_NP :
    precedenceConstrainedSchedulingDeadlineThreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 5 * Polynomial.X + 1, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x with
  | none => simp [precedenceConstrainedSchedulingDeadlineThreeDec, hx, verify]
  | some i =>
    simp only [precedenceConstrainedSchedulingDeadlineThreeDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨u, S, hu, h⟩ := complete hw hf
      refine ⟨delimit u ++ (S.map delimit).flatten, ?_, ?_⟩
      · have hlen : i.1.length ≤ x.length := decoded_fst_list_length_le hx
        have hsize := length_slots S h.2.2.2.2.1
        have hn := h.2.2.2.1
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        omega
      · rw [firstFrame_delimit, afterFrame_delimit]
        exact (check_iff hx (undelimitBlocks_flatten_delimit S) u).mpr h
    · rintro ⟨w, -, h⟩
      cases hs : undelimitBlocks (afterFrame w) with
      | none => simp [check, allF, hs] at h
      | some S => exact sound ((check_iff hx hs _).mp h)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree
