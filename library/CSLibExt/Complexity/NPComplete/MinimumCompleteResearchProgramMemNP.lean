/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCompleteResearchProgramDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# MINIMUM COMPLETE RESEARCH PROGRAM belongs to NP

The program itself can be exponentially large: every isolated problem must be in it. Instead,
list the problems **omitted** from the program, in increasing order. Every omission needs a
witnessing pair, so the list is short. Two binary counts, checked against this list and the
instance, suffice to check the budget.

A second list marks the HARD problems among the endpoints, including those classified by a
rule. Check that the marks are upward closed and that each omission follows from a marked
predecessor or an unmarked successor in the program. Upward closure rules out conflicting
classifications. The verifier also checks the strict order directly on the listed pairs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)

/-! ### The certificate on decoded data -/

private abbrev Instance := MinimumCompleteResearchProgramInstance

/-- Counts of selected and omitted problems, the omissions, and the HARD marks. -/
private abbrev Certificate := ℕ × ℕ × List ℕ × List ℕ

/-- The order can be checked by comparing pairs, without enumerating `Fin n`. -/
private def OrderCheck (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ E, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ ∀ q ∈ E, p.2 = q.1 → (p.1, q.2) ∈ E

private theorem orderCheck_iff (i : Instance) : OrderCheck i.1 i.2.1 ↔ WellFormed i := by
  constructor
  · intro h
    refine ⟨fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩, { irrefl := ?_, trans := ?_ }⟩
    · exact fun a ha => (h (a.val, a.val) ha).2.2.1 rfl
    · exact fun a b c hab hbc => (h (a.val, b.val) hab).2.2.2 (b.val, c.val) hbc rfl
  · rintro ⟨hr, ho⟩ ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := hr _ hp
    refine ⟨ha, hb, ?_, ?_⟩
    · intro he
      change a = b at he
      subst b
      exact ho.irrefl ⟨a, ha⟩ hp
    · rintro ⟨c, d⟩ hq he
      change b = c at he
      subst c
      exact ho.trans ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, (hr _ hq).2⟩ hp hq

/-- Every omitted problem is reached directly from a selected problem. -/
private def Covered (E : List (ℕ × ℕ)) (S H : List ℕ) : Prop :=
  ∀ y ∈ S, ∃ p ∈ E, (p.2 = y ∧ p.1 ∉ S ∧ p.1 ∈ H) ∨ (p.1 = y ∧ p.2 ∉ S ∧ p.2 ∉ H)

private def Valid (i : Instance) (c : Certificate) : Prop :=
  OrderCheck i.1 i.2.1 ∧ c.1 + c.2.1 = i.1 ∧ c.1 ≤ i.2.2 ∧ c.2.2.1.length = c.2.1 ∧
  c.2.2.1.Pairwise (· < ·) ∧ (∀ a ∈ c.2.2.1, a < i.1) ∧
  (∀ p ∈ i.2.1, p.1 ∈ c.2.2.2 → p.2 ∈ c.2.2.2) ∧ Covered i.2.1 c.2.2.1 c.2.2.2

private theorem sound {i : Instance} {c : Certificate} (h : Valid i c) :
    WellFormed i ∧ MinimumCompleteResearchProgramFeasible i := by
  obtain ⟨k, m, S, H⟩ := c
  obtain ⟨ho, hsum, hk, hm, hs, hb, hup, hcov⟩ := h
  have hw := (orderCheck_iff i).mp ho
  let O := Finset.univ.filter fun x : Fin i.1 => x.val ∈ S
  have mem (x : Fin i.1) : x ∈ Oᶜ ↔ x.val ∉ S := by simp [O]
  have hO : O.image Fin.val = S.toFinset := by
    ext a
    rw [Finset.mem_image, List.mem_toFinset]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2,
      fun ha => ⟨⟨a, hb a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩⟩
  have hc := congrArg Finset.card hO
  rw [Finset.card_image_of_injective _ Fin.val_injective,
    List.toFinset_card_of_nodup (hs.imp ne_of_lt)] at hc
  refine ⟨hw, Oᶜ, ?_, fun x => decide (x.val ∈ H), fun y => ⟨?_, ?_⟩⟩
  · rw [Finset.card_compl, Fintype.card_fin, hc, hm, ← hsum, Nat.add_sub_cancel]
    exact hk
  · by_cases hy : y.val ∈ S
    · obtain ⟨⟨a, b⟩, he, h₁ | h₂⟩ := hcov _ hy
      · obtain ⟨hEq, ha, hH⟩ := h₁
        change b = y.val at hEq
        subst b
        exact Or.inl ⟨⟨a, (hw.1 _ he).1⟩, (mem _).mpr ha, decide_eq_true hH, Or.inr he⟩
      · obtain ⟨hEq, hb', hH⟩ := h₂
        change a = y.val at hEq
        subst a
        exact Or.inr ⟨⟨b, (hw.1 _ he).2⟩, (mem _).mpr hb', decide_eq_false hH, Or.inr he⟩
    · by_cases hH : y.val ∈ H
      · exact Or.inl ⟨y, (mem _).mpr hy, decide_eq_true hH, Or.inl rfl⟩
      · exact Or.inr ⟨y, (mem _).mpr hy, decide_eq_false hH, Or.inl rfl⟩
  · rintro ⟨⟨a, -, ha, hay⟩, ⟨b, -, hb', hyb⟩⟩
    have hA : a.val ∈ H := of_decide_eq_true ha
    have hY : y.val ∈ H := hay.elim (fun e => e ▸ hA) (fun he => hup (a.val, y.val) he hA)
    apply of_decide_eq_false hb'
    exact hyb.elim (fun e => e ▸ hY) (fun he => hup (y.val, b.val) he hY)

/-- The two lists need at most two entries per pair each, all indices below `n`. -/
private def Short (i : Instance) (c : Certificate) : Prop :=
  ∀ L ∈ [c.2.2.1, c.2.2.2], L.length ≤ 2 * i.2.1.length ∧ ∀ a ∈ L, a < i.1

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : MinimumCompleteResearchProgramFeasible i) : ∃ c, Valid i c ∧ Short i c := by
  classical
  obtain ⟨X, hX, f, h⟩ := hf
  let A := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hA : A.length = 2 * i.2.1.length := by simp [A, two_mul]
  have ends (p : ℕ × ℕ) (hp : p ∈ i.2.1) : p.1 ∈ A ∧ p.2 ∈ A :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem hp),
      List.mem_append_right _ (List.mem_map_of_mem hp)⟩
  let S := (Xᶜ.image Fin.val).sort
  have hlen : S.length = Xᶜ.card := by
    rw [show S = (Xᶜ.image Fin.val).sort from rfl, Finset.length_sort,
      Finset.card_image_of_injective _ Fin.val_injective]
  have hS (x : Fin i.1) : x.val ∈ S ↔ x ∉ X := by
    simp [S, Finset.mem_image, Fin.val_inj]
  have hB : ∀ a ∈ S, a < i.1 := by
    intro a ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp ha)
    exact x.isLt
  let H := A.filter fun a => decide (∃ x : Fin i.1, x.val = a ∧ ForcedHard i X f x)
  have hH (x : Fin i.1) (hx : x.val ∈ A) : x.val ∈ H ↔ ForcedHard i X f x := by
    simp [H, hx, Fin.val_inj]
  have hcov : Covered i.2.1 S H := by
    intro a ha
    let y : Fin i.1 := ⟨a, hB a ha⟩
    have hy : y ∉ X := (hS y).mp ha
    rcases (h y).1 with ⟨x, hx, he, rfl | hxy⟩ | ⟨x, hx, he, rfl | hyx⟩
    · exact (hy hx).elim
    · exact ⟨(x.val, y.val), hxy, Or.inl ⟨rfl, mt (hS x).mp (not_not.mpr hx),
        (hH x (ends _ hxy).1).mpr ⟨x, hx, he, Or.inl rfl⟩⟩⟩
    · exact (hy hx).elim
    · exact ⟨(y.val, x.val), hyx, Or.inr ⟨rfl, mt (hS x).mp (not_not.mpr hx),
        fun hxH => (h x).2 ⟨(hH x (ends _ hyx).2).mp hxH, x, hx, he, Or.inl rfl⟩⟩⟩
  have hup : ∀ p ∈ i.2.1, p.1 ∈ H → p.2 ∈ H := by
    intro p hp hm
    let a : Fin i.1 := ⟨p.1, (hw.1 _ hp).1⟩
    let b : Fin i.1 := ⟨p.2, (hw.1 _ hp).2⟩
    apply (hH b (ends p hp).2).mpr
    obtain ⟨x, hx, hfx, hxa⟩ := (hH a (ends p hp).1).mp hm
    refine ⟨x, hx, hfx, Or.inr ?_⟩
    rcases hxa with rfl | hxa
    · exact hp
    · exact hw.2.trans x a b hxa hp
  have hs : S.Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise
  refine ⟨(X.card, Xᶜ.card, S, H), ⟨(orderCheck_iff _).mpr hw, ?_, hX, hlen, hs, hB, hup, hcov⟩, ?_⟩
  · simp
  · have sub : S ⊆ A := by
      intro a ha
      obtain ⟨p, hp, ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩⟩ := hcov a ha
      · exact (ends p hp).2
      · exact (ends p hp).1
    intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact ⟨(List.subperm_of_subset (hs.imp ne_of_lt) sub).length_le.trans_eq hA, hB⟩
    · refine ⟨(List.length_filter_le _ A).trans_eq hA, fun a ha => ?_⟩
      obtain ⟨x, rfl, -⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
      exact x.isLt

/-! ### Running the checks on frames

All numeric comparisons use decoded values: a payload need not be a canonical binary numeral.
The loops carry their fixed arguments in a delimited context followed by the last argument. -/

private abbrev Bits := List Bool

private theorem allSpec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {as : List α} {Q : α → Prop} (hx : bitDecode x = some as)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun b a hb =>
    Bool.eq_iff_iff.mpr ((h b a hb).trans decide_eq_true_iff.symm))]
  simp

private theorem anySpec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {as : List α} {Q : α → Prop} (hx : bitDecode x = some as)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx (fun b a hb =>
    Bool.eq_iff_iff.mpr ((h b a hb).trans decide_eq_true_iff.symm))]
  simp

private def marked (H a : Bits) : Bool :=
  anyF (fun u v => decide (decodeNat u = decodeNat v)) a H

private theorem marked_iff {H : Bits} {L : List ℕ} (hH : bitDecode H = some L) (a : Bits) :
    marked H a = true ↔ decodeNat a ∈ L := by
  rw [marked, anySpec (Q := fun b => decodeNat a = b) hH (fun v b hv => by
    simp only [Option.some.inj hv, decide_eq_true_eq])]
  simp

/-- Given two successive pairs in the context, does `e` join their outer endpoints? -/
private def shortcut (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame e))

private theorem shortcut_iff {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (p q : Bits) : anyF shortcut (delimit p ++ q) E = true ↔
      (decodeNat (firstFrame p), decodeNat (afterFrame q)) ∈ es := by
  rw [anySpec (Q := fun e => (decodeNat (firstFrame p), decodeNat (afterFrame q)) = e)
    hE (fun e a he => ?_)]
  · simp
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  simp only [shortcut, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
    Option.some.inj hb, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]

/-- With context `(p,E)`, check the transitive consequence of `p` and `q`. -/
private def transStep (c q : Bits) : Bool :=
  !decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (firstFrame q)) ||
    anyF shortcut (delimit (firstFrame c) ++ q) (afterFrame c)

private def orderRow (c p : Bits) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat (firstFrame c)) &&
    (decide (decodeNat (afterFrame p) < decodeNat (firstFrame c)) &&
    (!decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)) &&
    allF transStep (delimit p ++ afterFrame c) (afterFrame c)))

private theorem orderRows_iff {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (N : Bits) : allF orderRow (delimit N ++ E) E = true ↔ OrderCheck (decodeNat N) es := by
  unfold OrderCheck
  refine allSpec hE fun p a hp => ?_
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  simp only [orderRow, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Option.some.inj ha,
    Option.some.inj hb, ne_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine allSpec hE fun q b hq => ?_
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  simp only [transStep, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, shortcut_iff hE, Option.some.inj ha,
    Option.some.inj hb, Option.some.inj hc, Option.some.inj hd, or_iff_not_imp_left, not_not]

private def upward (H p : Bits) : Bool :=
  !marked H (firstFrame p) || marked H (afterFrame p)

/-- The context contains the omitted problem, the omissions and the HARD marks. -/
private def witness (c p : Bits) : Bool :=
  let y := firstFrame c
  let S := firstFrame (afterFrame c)
  let H := afterFrame (afterFrame c)
  (decide (decodeNat (afterFrame p) = decodeNat y) &&
    (!marked S (firstFrame p) && marked H (firstFrame p))) ||
  (decide (decodeNat (firstFrame p) = decodeNat y) &&
    (!marked S (afterFrame p) && !marked H (afterFrame p)))

private def coveredRow (c y : Bits) : Bool :=
  anyF witness (delimit y ++ afterFrame c) (firstFrame c)

private theorem covered_iff {E S H : Bits} {es : List (ℕ × ℕ)} {s h : List ℕ}
    (hE : bitDecode E = some es) (hS : bitDecode S = some s) (hH : bitDecode H = some h) :
    allF coveredRow (delimit E ++ (delimit S ++ H)) S = true ↔ Covered es s h := by
  unfold Covered
  refine allSpec hS fun y a hy => ?_
  rw [coveredRow, firstFrame_delimit, afterFrame_delimit]
  refine anySpec hE fun p e hp => ?_
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  simp only [witness, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, marked_iff hS, marked_iff hH, decide_eq_true_eq,
    Option.some.inj hu, Option.some.inj hv, Option.some.inj hy]

/-- Compare successive omissions, using `n` as an upper sentinel for the last one. -/
private def sortedCheck (N S : Bits) : Bool :=
  frameCountEq [] S || all2 (fun _ u v => decide (decodeNat u < decodeNat v)) [] S
    (afterFrame S ++ delimit N)

private theorem sorted_iff {S : Bits} {s : List ℕ} (hS : bitDecode S = some s) (N : Bits) :
    sortedCheck N S = true ↔ s.Pairwise (· < ·) ∧ ∀ a ∈ s, a < decodeNat N := by
  have shift : bitDecode (afterFrame S ++ delimit N) = some (s.tail ++ [decodeNat N]) := by
    rw [decode_list_nat] at hS ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hS
    have eq : afterFrame S ++ delimit N = ((bs.tail ++ [N]).map delimit).flatten := by
      rw [blocks_decode_sound hb]
      cases bs <;> simp [afterFrame_delimit]
    rw [eq, undelimitBlocks_flatten_delimit]
    simp [List.map_tail]
  have hcmp : sortedCheck N S = (decide (s.length = 0) || ascending id s (decodeNat N)) := by
    rw [sortedCheck, frameCountEq_decode hS, all2_decode (Q := fun a b => decide (a < b))
      hS shift (fun u v a b hu hv => by rw [Option.some.inj hu, Option.some.inj hv])]
    rfl
  rw [hcmp, Bool.or_eq_true, ascending_iff]
  cases s <;> simp

private def checkFields (N E B K M S H : Bits) : Bool :=
  allF orderRow (delimit N ++ E) E && decide (decodeNat K + decodeNat M = decodeNat N) &&
    !decide (decodeNat B < decodeNat K) && frameCountEq M S && sortedCheck N S &&
    allF upward H E && allF coveredRow (delimit E ++ (delimit S ++ H)) S

private def checkRaw (x w : Bits) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (afterFrame (afterFrame (afterFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

private theorem verify_iff {x w : Bits} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = true ↔ Valid i c := by
  obtain ⟨n, es, b⟩ := i
  obtain ⟨k, m, s, h⟩ := c
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hB⟩ := decode_pair_fields hr
  obtain ⟨hK, ht⟩ := decode_pair_fields hw
  obtain ⟨hM, hu⟩ := decode_pair_fields ht
  obtain ⟨hS, hH⟩ := decode_pair_fields hu
  have up : allF upward (afterFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame x)) =
      true ↔ ∀ p ∈ es, p.1 ∈ h → p.2 ∈ h := by
    refine allSpec hE fun p e hp => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp only [upward, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      marked_iff hH, Option.some.inj ha, Option.some.inj hb, or_iff_not_imp_left, not_not]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, checkFields, Valid,
    Bool.and_eq_true, orderRows_iff hE, frameCountEq_decode hS, sorted_iff hS, up,
    covered_iff hE hS hH, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_lt, Option.some.inj hN, Option.some.inj hB, Option.some.inj hK, Option.some.inj hM,
    and_assoc]

/-! ### Polynomial time on the actual bit strings -/

private theorem polyMarked {H a : Bits → Bits} (hH : IsPolyTime H) (ha : IsPolyTime a) :
    IsPolyTime fun z => marked (H z) (a z) :=
  polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
    (polyNatEq polyFirstFrame polyAfterFrame) ha hH

private theorem polyOrderRow : IsPolyTime fun z => orderRow (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have edge : IsPolyTime fun z => shortcut (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatEq ((f.comp f).comp f) (a.comp f))
      (polyNatEq ((f.comp a).comp a) (a.comp a))
  have step : IsPolyTime fun z => transStep (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyNatEq ((f.comp f).comp a) (a.comp f)))
      (polyAnyF edge (polyPack (f.comp f) a) (f.comp a))
  exact combine Bool.and (polyNatLt (a.comp f) (f.comp f))
    (combine Bool.and (polyNatLt (a.comp a) (f.comp f))
      (combine Bool.and (polyNotB (polyNatEq (a.comp f) (a.comp a)))
        (polyAllF step (polyPack a (f.comp a)) (f.comp a))))

private theorem polyCoveredRow : IsPolyTime fun z => coveredRow (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have y := f.comp f
  have s := (f.comp a).comp f
  have h := (f.comp a).comp a
  have u := a.comp f
  have v := a.comp a
  have step : IsPolyTime fun z => witness (firstFrame z) (afterFrame z) :=
    combine Bool.or
      (combine Bool.and (polyNatEq v y)
        (combine Bool.and (polyNotB (polyMarked s u)) (polyMarked h u)))
      (combine Bool.and (polyNatEq u y)
        (combine Bool.and (polyNotB (polyMarked s v)) (polyNotB (polyMarked h v))))
  exact polyAnyF step (polyPack a (f.comp a)) (f.comp f)

private theorem polySorted {N S : Bits → Bits} (hn : IsPolyTime N) (hs : IsPolyTime S) :
    IsPolyTime fun z => sortedCheck (N z) (S z) := by
  have nil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst ([] : Bits)
  exact combine Bool.or (polyFrameCountEq nil hs)
    (polyAll2 (P := fun _ u v => decide (decodeNat u < decodeNat v))
      (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)) nil hs
      (StreamScan.polyAppend (hs.comp polyAfterFrame) (hn.comp StreamScan.polyDelimit)))

private theorem polyRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun z => checkRaw (X z) (W z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have up : IsPolyTime fun z => upward (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyMarked f (a.comp f))) (polyMarked f (a.comp a))
  have n := hx.comp f
  have e := (hx.comp a).comp f
  have b := (hx.comp a).comp a
  have k := hw.comp f
  have m := (hw.comp a).comp f
  have s := ((hw.comp a).comp a).comp f
  have h := ((hw.comp a).comp a).comp a
  have order := polyAllF polyOrderRow (polyPack n e) e
  have counts := combine Bool.and (combine Bool.and order (polyNatAdd k m n))
    (polyNotB (polyNatLt b k))
  have omissions := combine Bool.and (combine Bool.and counts (polyFrameCountEq m s))
    (polySorted n s)
  exact combine Bool.and (combine Bool.and omissions (polyAllF up h e))
    (polyAllF polyCoveredRow (polyPack e (polyPack s h)) s)

private theorem polyVerify : IsPolyTime verify := by
  have readBits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have nat := polyDecodable_nat
  have input : PolyDecodable Instance :=
    polyDecodable_prod nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat)) nat)
  have nums := polyDecodable_list nat
  have cert : PolyDecodable Certificate :=
    polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nums nums))
  have raw := combine Bool.and (combine Bool.and (input _ x) (cert _ w)) (polyRaw x w)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw raw
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### Certificate length and NP membership -/

private theorem length_bound {x : Bits} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hv : Valid i c) (hs : Short i c) :
    (bitEncode c).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, b⟩ := i
  obtain ⟨k, m, S, H⟩ := c
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length := by
    obtain ⟨u, v, rfl, hu, -⟩ := decoded_pair_parts hx
    rw [List.length_append, length_delimit, ← show decodeNat u = n from Option.some.inj hu]
    have := size_decodeNat_le u
    omega
  have count : k + m = n := hv.2.1
  have hk := (Nat.size_le_size (show k ≤ n by omega)).trans hn
  have hm := (Nat.size_le_size (show m ≤ n by omega)).trans hn
  have bound (L : List ℕ) (hl : L ∈ [S, H]) :
      (bitEncode L).length ≤ 2 * x.length * (2 * x.length + 1) := by
    obtain ⟨hlen, hb⟩ := hs L hl
    exact (list_nat_encode_length_le L x.length fun a ha =>
      (Nat.size_le_size (hb a ha).le).trans hn).trans
        (Nat.mul_le_mul_right _ (hlen.trans (Nat.mul_le_mul_left 2 he)))
  have hS := bound S (by simp)
  have hH := bound H (by simp)
  change (delimit (encodeNat k) ++ (delimit (encodeNat m) ++
    (delimit (bitEncode S) ++ bitEncode H))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith

/-- **MINIMUM COMPLETE RESEARCH PROGRAM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCompleteResearchProgram_mem_NP :
    minimumCompleteResearchProgramDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [minimumCompleteResearchProgramDec, hx, verify]
  | some i =>
    simp only [minimumCompleteResearchProgramDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hv, hs⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using length_bound hx hv hs,
        (verify_iff hx (bitDecode_bitEncode c)).mpr hv⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram
