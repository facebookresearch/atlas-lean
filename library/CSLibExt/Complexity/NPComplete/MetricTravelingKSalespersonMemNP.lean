/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricTravelingKSalespersonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.MultipleKnapsackVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# METRIC TRAVELING K-SALESPERSON belongs to NP

The certificate lists the cities in order (omitting `0`) and a family of subtours (omitting
both copies of the depot). Each visit carries a remaining budget. From `(s, K)` to `(s, 0)`
the budgets decrease strictly and each drop pays for the corresponding leg. Checking that a
city determines its budget before the final return thus rules out repetitions. Conversely,
label each interior visit by the exact length still to travel. Even for binary `k` we need at
most one subtour per city: keep one covering tour for each city and discard duplicates.

The verifier uses `FrameLoop` on the original bits. It checks the city enumeration and uses
it to test coverage and the metric axioms, so it never iterates up to a binary input without a
corresponding list. Two-item MULTIPLE KNAPSACK checks compare binary sums in both directions,
for the triangle inequality and the budget drops.

The raw-input interface follows `KFacilityLocationMemNP`. The adjacent-budget test adapts the
shifted-list idea of `MaximumWeightConnectedSubgraphMemNP` to closed routes with fixed endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricTravelingKSalesperson

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open TravelingRepairman (dist routeLength)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Tour := List (ℕ × ℕ)
private abbrev Certificate := List ℕ × List Tour

variable (i : MetricTravelingKSalespersonInstance)

private def visits (t : Tour) : Tour := (i.2.2.1, i.2.2.2.2) :: t

private def leg (a b : ℕ × ℕ) : Prop :=
  b.2 < a.2 ∧ dist (toMetric i) a.1 b.1 + b.2 ≤ a.2

private def Valid (t : Tour) : Prop :=
  List.IsChain (leg i) (visits i t ++ [(i.2.2.1, 0)]) ∧
    ∀ a ∈ visits i t, a.1 < i.1 ∧ ∀ b ∈ visits i t, a.1 = b.1 → a.2 = b.2

private def Covers (ts : List Tour) : Prop :=
  ts.length ≤ i.2.2.2.1 ∧ (∀ t ∈ ts, Valid i t) ∧
    ∀ c < i.1, ∃ t ∈ ts, c ∈ (visits i t).map Prod.fst

/-! ### Budgets and subtours -/

private theorem cost_le (a : ℕ × ℕ) (t : Tour)
    (h : List.IsChain (leg i) (a :: t ++ [(i.2.2.1, 0)])) :
    routeLength (toMetric i) (a.1 :: t.map Prod.fst ++ [i.2.2.1]) ≤ a.2 := by
  induction t generalizing a with
  | nil =>
    simpa [routeLength] using (List.isChain_pair.mp h).2
  | cons b t ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp h
    exact (Nat.add_le_add_left (ih b ht) _).trans hab.2

private theorem decreasing {t : Tour} (h : Valid i t) :
    List.Pairwise (· > ·) ((visits i t).map Prod.snd) := by
  have hc : List.IsChain (· > ·) ((visits i t ++ [(i.2.2.1, 0)]).map Prod.snd) :=
    (List.isChain_map _).2 (h.1.imp fun _ _ hab => hab.1)
  rw [List.map_append] at hc
  exact (List.pairwise_append.mp hc.pairwise).1

private theorem distinct {t : Tour} (h : Valid i t) : ((visits i t).map Prod.fst).Nodup :=
  (List.Nodup.of_map Prod.snd (decreasing i h).nodup).map_on fun a ha b hb he =>
    Prod.ext he ((h.2 a ha).2 b hb he)

private theorem sound {ts : List Tour} (h : Covers i ts) :
    MetricTravelingKSalespersonFeasible i := by
  refine ⟨ts.map fun t => (visits i t).map Prod.fst, by simpa using h.1, ?_, ?_⟩
  · intro l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    have hv := h.2.1 t ht
    refine ⟨rfl, distinct i hv, ?_, cost_le i _ _ hv.1⟩
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (hv.2 a ha).1
  · intro c hc
    obtain ⟨t, ht, hct⟩ := h.2.2 c hc
    exact ⟨_, List.mem_map_of_mem ht, hct⟩

private def label : List ℕ → Tour
  | [] => []
  | c :: t => (c, routeLength (toMetric i) (c :: t ++ [i.2.2.1])) :: label t

private theorem label_chain (hw : WellFormed i) (a b : ℕ) (t : List ℕ)
    (ha : a ≠ i.2.2.1 ∨ 0 < b) (hs : i.2.2.1 ∉ t) (hn : (a :: t).Nodup)
    (hlt : ∀ c ∈ a :: t, c < i.1) (hle : routeLength (toMetric i) (a :: t ++ [i.2.2.1]) ≤ b) :
    List.IsChain (leg i) ((a, b) :: label i t ++ [(i.2.2.1, 0)]) := by
  induction t generalizing a b with
  | nil =>
    have h : dist (toMetric i) a i.2.2.1 + 0 ≤ b := hle
    refine List.isChain_pair.mpr ⟨?_, h⟩
    exact ha.elim (fun he => (hw.2.1 a (hlt a (by simp)) i.2.2.1 hw.1.2.2.1 he).trans_le
      (Nat.le_trans (Nat.le_add_right _ _) h)) id
  | cons c t ih =>
    rw [List.forall_mem_cons] at hlt
    rw [List.nodup_cons] at hn
    simp only [List.mem_cons, not_or] at hs
    have hd := hw.2.1 a hlt.1 c (hlt.2 c (by simp)) (fun he => hn.1 (by simp [he]))
    have h : dist (toMetric i) a c + routeLength (toMetric i) (c :: t ++ [i.2.2.1]) ≤ b := hle
    rw [label]
    exact List.isChain_cons_cons.mpr ⟨⟨(Nat.lt_add_of_pos_left hd).trans_le h, h⟩,
      ih c _ (Or.inl (Ne.symm hs.1)) hs.2 hn.2 hlt.2 le_rfl⟩

/-- Retain a covering family with at most as many subtours as cities, even if `k` is larger. -/
private theorem complete (hw : WellFormed i) (hf : MetricTravelingKSalespersonFeasible i) :
    ∃ ts, Covers i ts ∧ ts.length ≤ i.1 := by
  classical
  obtain ⟨ls, hlen, hl, hc⟩ := hf
  choose f hf hcov using fun c : Fin i.1 => hc c c.isLt
  let s := Finset.univ.image f
  have hsub : s ⊆ ls.toFinset := by
    intro l h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (hf c)
  have he (l : List ℕ) (h : l ∈ ls) : (visits i (label i l.tail)).map Prod.fst = l := by
    have hm (t : List ℕ) : (label i t).map Prod.fst = t := by
      induction t <;> simp_all only [label, List.map_nil, List.map_cons]
    rw [visits, List.map_cons, hm]
    exact List.cons_head?_tail (hl l h).1
  refine ⟨s.toList.map (fun l => label i l.tail), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen)
  · intro t ht
    obtain ⟨l, hsl, rfl⟩ := List.mem_map.mp ht
    have h := List.mem_toFinset.mp (hsub (Finset.mem_toList.mp hsl))
    obtain ⟨hh, hn, hlt, hcst⟩ := hl l h
    have hm := he l h
    refine ⟨?_, fun a ha => ⟨hlt _ (hm ▸ List.mem_map_of_mem ha), fun b hb hab => ?_⟩⟩
    · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
      exact label_chain i hw _ _ t (Or.inr hw.2.2.2) (List.nodup_cons.mp hn).1 hn hlt hcst
    · rw [← hm] at hn
      exact congrArg Prod.snd (List.inj_on_of_nodup_map hn ha hb hab)
  · intro c h
    let j : Fin i.1 := ⟨c, h⟩
    have hj : f j ∈ s.toList := Finset.mem_toList.mpr (Finset.mem_image_of_mem f (by simp))
    exact ⟨_, List.mem_map_of_mem hj, by rw [he _ (hf j)]; exact hcov j⟩
  · rw [List.length_map, Finset.length_toList]
    simpa [s] using (Finset.card_image_le (f := f) (s := Finset.univ))

/-! ### Reading the checks on framed lists -/

private abbrev Bits := List Bool

private theorem all_iff {α : Type} [BitstringEncoding α] {xs : List α} {c w : Bits}
    {p : Bits → Bits → Bool} (hw : bitDecode w = some xs) (q : α → Prop)
    (hp : ∀ u a, bitDecode u = some a → (p c u = true ↔ q a)) :
    allF p c w = true ↔ ∀ a ∈ xs, q a := by
  classical
  rw [allF_decode hw (Q := fun a => decide (q a)) (fun u a h => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hp u a h)]
  simp

private theorem any_iff {α : Type} [BitstringEncoding α] {xs : List α} {c w : Bits}
    {p : Bits → Bits → Bool} (hw : bitDecode w = some xs) (q : α → Prop)
    (hp : ∀ u a, bitDecode u = some a → (p c u = true ↔ q a)) :
    anyF p c w = true ↔ ∃ a ∈ xs, q a := by
  classical
  rw [anyF_decode hw (Q := fun a => decide (q a)) (fun u a h => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hp u a h)]
  simp

/-- A simultaneous scan of a list with a prepended start and the same list with an appended
finish tests exactly the adjacent links, including when the list is empty. -/
private theorem chain_iff {α : Type} [BitstringEncoding α] {xs : List α} {a b : α}
    {c w u v : Bits} {p : Bits → Bits → Bits → Bool} (hw : bitDecode w = some xs)
    (hu : bitDecode u = some a) (hv : bitDecode v = some b) (r : α → α → Prop)
    (hp : ∀ y z d e, bitDecode y = some d → bitDecode z = some e → (p c y z = true ↔ r d e)) :
    all2 p c (delimit u ++ w) (w ++ delimit v) = true ↔ List.IsChain r (a :: xs ++ [b]) := by
  classical
  have h₁ : bitDecode (delimit u ++ w) = some (a :: xs) := by
    rw [decode_list_delimit, hu, hw]; rfl
  have h₂ : bitDecode (w ++ delimit v) = some (xs ++ [b]) := by
    change (undelimitBlocks w).bind (List.mapM bitDecode) = some xs at hw
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
    have he : w ++ delimit v = ((bs ++ [v]).map delimit).flatten := by
      simp [blocks_decode_sound hb]
    change (undelimitBlocks (w ++ delimit v)).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
    exact List.rel_append (List.mapM_eq_some_iff_forall₂.mp hm) (.cons hv .nil)
  rw [all2_decode h₁ h₂ (Q := fun d e => decide (r d e)) (fun y z d e hy hz => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hp y z d e hy hz),
    List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

/-- A lookup beyond the list decodes to the chosen default when the empty word does.
This extends `FrameLoop.frameAt_decode` to the two defaulted lookups in `dist`. -/
private theorem lookup {α : Type} [BitstringEncoding α] {l : List α} {w : Bits}
    (h : bitDecode w = some l) (j : Bits) {d : α} (hd : bitDecode [] = some d) :
    bitDecode (frameAt j w) = some (l.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · change (undelimitBlocks w).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl : bs.length ≤ decodeNat j := by
      rw [← length_eq_of_mapM_eq_some bitDecode hm]
      exact not_lt.mp hj
    simp only [frameAt, hb, List.getD_eq_default _ _ hl,
      List.getD_eq_default _ _ (not_lt.mp hj), hd]

private def entry (m a b : Bits) := frameAt b (frameAt a m)

private theorem entry_eq {m : Bits} (h : bitDecode m = some i.2.1) (a b : Bits) :
    decodeNat (entry m a b) = dist (toMetric i) (decodeNat a) (decodeNat b) :=
  Option.some.inj (lookup (lookup h a (d := []) rfl) b (d := 0) rfl)

/-! ### City enumeration and metric axioms -/

private def enumeration (n u : Bits) : Bool :=
  frameCountEq n (delimit [] ++ u) &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] (delimit [] ++ u) (u ++ delimit n)

private theorem enumeration_iff {n u : Bits} {cs : List ℕ} (hu : bitDecode u = some cs) :
    enumeration n u = true ↔ 0 :: cs = List.range (decodeNat n) := by
  have h : bitDecode (delimit [] ++ u) = some (0 :: cs) := by
    rw [decode_list_delimit, hu]; rfl
  rw [enumeration, Bool.and_eq_true, frameCountEq_decode h, decide_eq_true_eq,
    chain_iff hu (a := 0) rfl (b := decodeNat n) rfl (· < ·) (fun _ _ _ _ ha hb => by
      rw [decide_eq_true_eq, Option.some.inj ha, Option.some.inj hb])]
  constructor
  · rintro ⟨hl, hc⟩
    obtain ⟨hs, -, hb⟩ := List.pairwise_append.mp hc.pairwise
    have hp := hs.nodup.subperm (l₂ := List.range (decodeNat n)) fun a ha =>
      List.mem_range.mpr (hb a ha _ (by simp))
    exact List.Perm.eq_of_pairwise' hs List.pairwise_lt_range
      (hp.perm_of_length_le (by rw [hl, List.length_range]))
  · intro he
    rw [he, List.length_range, ← List.range_succ]
    exact ⟨rfl, List.pairwise_lt_range.isChain⟩

-- The nested loops over a, b and c pass the context as a framed pair. The outer loop
-- carries (matrix, cities), the middle one ((matrix, cities), a), the last ((matrix, a), b).
private def triangle (q c : Bits) : Bool :=
  let m := firstFrame (firstFrame q)
  let a := afterFrame (firstFrame q)
  let b := afterFrame q
  decide (decodeNat (entry m a c) ≤ decodeNat (entry m a b) + decodeNat (entry m b c))

private def pairCheck (q b : Bits) : Bool :=
  let m := firstFrame (firstFrame q)
  let u := afterFrame (firstFrame q)
  let a := afterFrame q
  decide (decodeNat (entry m a b) = decodeNat (entry m b a)) &&
    (decide (decodeNat a = decodeNat b) || decide (0 < decodeNat (entry m a b))) &&
    allF triangle (delimit (delimit m ++ a) ++ b) u

private def cityCheck (q a : Bits) : Bool :=
  decide (decodeNat (entry (firstFrame q) a a) = 0) &&
    allF pairCheck (delimit q ++ a) (afterFrame q)

private theorem cityCheck_iff {m u : Bits} (hm : bitDecode m = some i.2.1)
    (hu : bitDecode u = some (List.range i.1)) :
    allF cityCheck (delimit m ++ u) u = true ↔
      (∀ a < i.1, dist (toMetric i) a a = 0) ∧
      (∀ a < i.1, ∀ b < i.1, dist (toMetric i) a b = dist (toMetric i) b a) ∧
      (∀ a < i.1, ∀ b < i.1, ∀ c < i.1, dist (toMetric i) a c ≤
        dist (toMetric i) a b + dist (toMetric i) b c) ∧
      (∀ a < i.1, ∀ b < i.1, a ≠ b → 0 < dist (toMetric i) a b) := by
  let d := dist (toMetric i)
  have htri (a b : Bits) : allF triangle (delimit (delimit m ++ a) ++ b) u = true ↔
      ∀ c < i.1, d (decodeNat a) c ≤ d (decodeNat a) (decodeNat b) + d (decodeNat b) c := by
    simp only [← List.mem_range (n := i.1)]
    apply all_iff hu
    intro z c hz
    simp only [triangle, firstFrame_delimit, afterFrame_delimit, decide_eq_true_eq,
      entry_eq i hm, Option.some.inj hz, d]
  have hpair (a : Bits) : allF pairCheck (delimit (delimit m ++ u) ++ a) u = true ↔
      ∀ b < i.1, (d (decodeNat a) b = d b (decodeNat a) ∧
        (decodeNat a = b ∨ 0 < d (decodeNat a) b)) ∧
        ∀ c < i.1, d (decodeNat a) c ≤ d (decodeNat a) b + d b c := by
    simp only [← List.mem_range (n := i.1)]
    apply all_iff hu
    intro y b hy
    simp only [pairCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, htri, entry_eq i hm, Option.some.inj hy, d,
      List.mem_range]
  rw [all_iff hu (fun a => d a a = 0 ∧ ∀ b < i.1, (d a b = d b a ∧ (a = b ∨ 0 < d a b)) ∧
      ∀ c < i.1, d a c ≤ d a b + d b c) (fun x a hx => by
    simp only [cityCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      decide_eq_true_eq, hpair, entry_eq i hm, Option.some.inj hx, d])]
  simp only [List.mem_range, forall_and, d, ← or_iff_not_imp_left]
  tauto

/-! ### Checking visits and coverage on the original bits -/

private def legCheck (m a b : Bits) : Bool :=
  decide (decodeNat (afterFrame b) < decodeNat (afterFrame a)) &&
    decide (decodeNat (entry m (firstFrame a) (firstFrame b)) + decodeNat (afterFrame b) ≤
      decodeNat (afterFrame a))

private def consistent (a b : Bits) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def visitCheck (q a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (firstFrame q)) &&
    allF consistent a (afterFrame q)

private def matrix (x : Bits) := firstFrame (afterFrame x)
private def depot (x : Bits) := firstFrame (afterFrame (afterFrame x))
private def limits (x : Bits) := afterFrame (afterFrame (afterFrame x))
private def start (x : Bits) := delimit (depot x) ++ afterFrame (limits x)

private def tourCheck (x t : Bits) : Bool :=
  let v := delimit (start x) ++ t
  all2 legCheck (matrix x) v (t ++ delimit (delimit (depot x) ++ [])) &&
    allF visitCheck (delimit (firstFrame x) ++ v) v

private def hasCity (c t : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat (firstFrame b))) (firstFrame c)
    (delimit (afterFrame c) ++ t)

private def covered (q c : Bits) : Bool := anyF hasCity (delimit c ++ firstFrame q) (afterFrame q)

private def check (x w : Bits) : Bool :=
  let n := firstFrame x
  let u := delimit [] ++ firstFrame w
  let ts := afterFrame w
  enumeration n (firstFrame w) && frameCountEq n (matrix x) &&
    allF frameCountEq n (matrix x) && decide (decodeNat (depot x) < decodeNat n) &&
    allF cityCheck (delimit (matrix x) ++ u) u &&
    decide (0 < decodeNat (firstFrame (limits x))) &&
    decide (0 < decodeNat (afterFrame (limits x))) &&
    !frameLt (firstFrame (limits x)) ts && allF tourCheck x ts &&
    allF covered (delimit (start x) ++ ts) u

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MetricTravelingKSalespersonInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem tourCheck_iff {x w : Bits} {t : Tour} (hn : decodeNat (firstFrame x) = i.1)
    (hm : bitDecode (matrix x) = some i.2.1) (hs : decodeNat (depot x) = i.2.2.1)
    (hb : bitDecode (start x) = some (i.2.2.1, i.2.2.2.2)) (ht : bitDecode w = some t) :
    tourCheck x w = true ↔ Valid i t := by
  have hv : bitDecode (delimit (start x) ++ w) = some (visits i t) := by
    rw [decode_list_delimit, hb, ht]; rfl
  have hz : bitDecode (delimit (depot x) ++ []) = some (i.2.2.1, 0) := by
    rw [NatPair.decode_pair_nat, undelimit_delimit]; simp only [Option.map_some, hs]; rfl
  simp only [tourCheck, Bool.and_eq_true, Valid]
  refine and_congr (chain_iff ht hb hz (leg i) ?_) (all_iff hv _ ?_)
  · rintro y z ⟨a, b⟩ ⟨d, e⟩ hy hz
    obtain ⟨ha, hb⟩ := decode_pair_fields hy
    obtain ⟨hd, he⟩ := decode_pair_fields hz
    simp only [legCheck, Bool.and_eq_true, decide_eq_true_eq, entry_eq i hm,
      Option.some.inj ha, Option.some.inj hb, Option.some.inj hd, Option.some.inj he, leg]
  · rintro y ⟨a, b⟩ hy
    obtain ⟨ha, hb⟩ := decode_pair_fields hy
    simp only [visitCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      decide_eq_true_eq, hn, Option.some.inj ha]
    refine and_congr_right fun _ => all_iff hv _ ?_
    rintro z ⟨d, e⟩ hz
    obtain ⟨hd, he⟩ := decode_pair_fields hz
    simp only [consistent, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Option.some.inj ha, Option.some.inj hb, Option.some.inj hd,
      Option.some.inj he, imp_iff_not_or]

private theorem covered_iff {u v w : Bits} {ts : List Tour}
    (hu : bitDecode u = some (List.range i.1)) (hv : bitDecode v = some (i.2.2.1, i.2.2.2.2))
    (hw : bitDecode w = some ts) :
    allF covered (delimit v ++ w) u = true ↔
      ∀ c < i.1, ∃ t ∈ ts, c ∈ (visits i t).map Prod.fst := by
  simp only [← List.mem_range (n := i.1)]
  apply all_iff hu
  intro y c hy
  simp only [covered, firstFrame_delimit, afterFrame_delimit]
  apply any_iff hw
  intro z t hz
  have h : bitDecode (delimit v ++ z) = some (visits i t) := by
    rw [decode_list_delimit, hv, hz]; rfl
  simp only [hasCity, firstFrame_delimit, afterFrame_delimit, List.mem_map]
  apply any_iff h
  rintro b ⟨a, d⟩ hb
  rw [decide_eq_true_eq, Option.some.inj hy, Option.some.inj (decode_pair_fields hb).1, eq_comm]

private theorem check_iff {x w : Bits} {cs : List ℕ} {ts : List Tour}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (cs, ts)) :
    check x w = true ↔ 0 :: cs = List.range i.1 ∧ WellFormed i ∧ Covers i ts := by
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨hm, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hk, hK⟩ := decode_pair_fields h₃
  obtain ⟨hc, ht⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have es : decodeNat (depot x) = i.2.2.1 := Option.some.inj hs
  have hb : bitDecode (start x) = some (i.2.2.1, i.2.2.2.2) := by
    rw [start, NatPair.decode_pair_nat, undelimit_delimit]
    exact congrArg some (Prod.ext es (Option.some.inj hK))
  change bitDecode (matrix x) = some i.2.1 at hm
  have ek : decodeNat (firstFrame (limits x)) = i.2.2.2.1 := Option.some.inj hk
  have eK : decodeNat (afterFrame (limits x)) = i.2.2.2.2 := Option.some.inj hK
  simp only [check, Bool.and_eq_true, enumeration_iff hc, en, and_assoc]
  refine and_congr_right fun he => ?_
  have hu : bitDecode (delimit [] ++ firstFrame w) = some (List.range i.1) := by
    rw [← he, decode_list_delimit, hc]; rfl
  rw [frameCountEq_decode hm, all_iff hm (fun r => r.length = i.1) (fun _ _ hr => by
      rw [frameCountEq_decode hr, en, decide_eq_true_eq]), cityCheck_iff i hm hu,
    frameLt_decode ht, all_iff ht (Valid i) (fun _ _ => tourCheck_iff i en hm es hb),
    covered_iff i hu hb ht]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt, en, es, ek,
    eK, WellFormed, TravelingRepairman.WellFormed, toMetric, Covers, and_assoc]

/-! ### Polynomial running time -/

/-- With both items selected, a single knapsack checks the sum of two weights against the
capacity and the sum of two values against the target. Use zero weights for a triangle test,
or zero values for a budget test. -/
private theorem polySums {a b c d e f : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) &&
      decide (decodeNat (d s) ≤ decodeNat (e s) + decodeNat (f s)) := by
  have norm {g : Bits → Bits} (hg : IsPolyTime g) :
      IsPolyTime fun s => bitEncode (decodeNat (g s)) := by
    simp only [BinaryNatEncoding.bitEncode_nat, ← normalizeNat_eq_encode_decode]
    exact hg.comp NormalizeMachine.isPolyTime_normalizeNat
  have hi : IsPolyTime fun s => bitEncode ([(decodeNat (a s), decodeNat (e s)),
      (decodeNat (b s), decodeNat (f s))], [decodeNat (c s)], decodeNat (d s)) :=
    polyPack (polyPack (polyPack (norm ha) (norm he))
      (polyPack (polyPack (norm hb) (norm hf)) (polyConst [])))
      (polyPack (polyPack (norm hc) (polyConst [])) (norm hd))
  have hp := (polyPair hi (polyConst [true, true])).comp MultipleKnapsack.Verify.isPolyTime_mkCheck
  convert hp using 2 with s
  simp [Function.comp_apply, MultipleKnapsack.mkCheck, bitDecode_bitEncode,
    MultipleKnapsack.loopCheck, MultipleKnapsack.maskTake, MultipleKnapsack.orStep,
    Cslib.Complexity.Karp.SSVerify.pick, List.replicate_succ]

private theorem polyEntry {m a b : Bits → Bits} (hm : IsPolyTime m) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => entry (m s) (a s) (b s) :=
  polyFrameAt hb (polyFrameAt ha hm)

private theorem polyCityCheck : IsPolyTime fun s => cityCheck (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have Z := polyConst []
  have M := (F.comp F).comp F
  have U := (F.comp F).comp A
  have X := F.comp A
  have htri : IsPolyTime fun s => triangle (firstFrame s) (afterFrame s) := by
    have h := polySums Z Z Z (polyEntry M U A) (polyEntry M U X) (polyEntry M X A)
    simpa only [triangle, show decodeNat [] = 0 from rfl, zero_add, decide_true, le_refl,
      Bool.true_and, Function.comp_def] using h
  have hp : IsPolyTime fun s => pairCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (polyEntry M X A) (polyEntry M A X))
      (combine Bool.or (polyNatEq X A) (polyNatLt Z (polyEntry M X A))))
      (polyAllF htri (polyPack (polyPack M X) A) U)
  exact combine Bool.and (polyNatEq (polyEntry (F.comp F) A A) Z)
    (polyAllF hp (polyPack F A) X)

private theorem polyTourCheck : IsPolyTime fun s => tourCheck (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have Z := polyConst []
  have X := A.comp F
  have Y := A.comp A
  have hleg : IsPolyTime fun s => legCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have h := polySums (polyEntry F (X.comp F) (Y.comp F)) (Y.comp A) (X.comp A) Z Z Z
    refine combine Bool.and (polyNatLt (Y.comp A) (X.comp A)) ?_
    simpa only [show decodeNat [] = 0 from rfl, zero_add, decide_true, le_refl,
      Bool.and_true, Function.comp_def] using h
  have he : IsPolyTime fun s => consistent (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (F.comp F) X)) (polyNatEq (F.comp A) Y)
  have hv : IsPolyTime fun s => visitCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt X (F.comp F)) (polyAllF he A (F.comp A))
  have hs := (F.comp Y).comp F
  have hi := polyPack hs (((F.comp Y).comp A).comp A)
  have ht := polyPack hi A
  exact combine Bool.and
    (polyAll2 hleg (F.comp X) ht (polyAppend A ((polyPack hs Z).comp polyDelimit)))
    (polyAllF hv (polyPack (F.comp F) ht) ht)

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have Z := polyConst []
  have hn := hx.comp F
  have hm := (hx.comp A).comp F
  have hs := ((hx.comp A).comp A).comp F
  have hk := (((hx.comp A).comp A).comp A).comp F
  have hK := (((hx.comp A).comp A).comp A).comp A
  have hu := polyPack Z (hw.comp F)
  have ht := hw.comp A
  have henum : IsPolyTime fun s => enumeration (firstFrame (x s)) (firstFrame (w s)) :=
    combine Bool.and (polyFrameCountEq hn hu) (polyAll2 (P := fun _ a b =>
      decide (decodeNat a < decodeNat b)) (polyNatLt (A.comp F) (A.comp A)) Z hu
        (polyAppend (hw.comp F) (hn.comp polyDelimit)))
  have hh : IsPolyTime fun s => hasCity (firstFrame s) (afterFrame s) :=
    polyAnyF (P := fun a b => decide (decodeNat a = decodeNat (firstFrame b)))
      (polyNatEq F (A.comp F)) (F.comp F) (polyPack (F.comp A) A)
  have hc : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    polyAnyF hh (polyPack A (F.comp F)) (F.comp A)
  have hshape := combine Bool.and (combine Bool.and henum (polyFrameCountEq hn hm))
    (polyAllF (P := frameCountEq) (polyFrameCountEq F A) hn hm)
  have hmetric := combine Bool.and (combine Bool.and hshape (polyNatLt hs hn))
    (polyAllF polyCityCheck (polyPack hm hu) hu)
  have hbounds := combine Bool.and (combine Bool.and (combine Bool.and hmetric (polyNatLt Z hk))
    (polyNatLt Z hK)) (polyNotB (polyFrameLt hk ht))
  exact combine Bool.and (combine Bool.and hbounds (polyAllF polyTourCheck hx ht))
    (polyAllF hc (polyPack (polyPack hs hK) ht) hu)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have N := polyDecodable_nat
  have L := polyDecodable_list N
  have hi := polyDecodable_prod N (polyDecodable_prod (polyDecodable_list L)
    (polyDecodable_prod N (polyDecodable_prod N N)))
  have hc := polyDecodable_prod L (polyDecodable_list (polyDecodable_list (polyDecodable_prod N N)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Bounding the certificate -/

/-- The framed list size bound, as used in `MinimumEquivalentDigraphMemNP`, here summed
using `List.sum_le_length_nsmul` with a separate bound on the number of entries. -/
private theorem list_bound {α : Type} [BitstringEncoding α] {xs : List α} {n b : ℕ}
    (hl : xs.length ≤ n) (hb : ∀ x ∈ xs, (bitEncode x).length ≤ b) :
    (bitEncode xs).length ≤ n * (2 * b + 1) := by
  change ((xs.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * b + 1) ?_).trans ?_
  · intro m hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hb a ha)) _
  · simpa only [List.length_map, smul_eq_mul] using Nat.mul_le_mul_right (2 * b + 1) hl

private theorem tour_bound {t : Tour} {n : ℕ} (ht : Valid i t) (hn : i.1 ≤ n)
    (hk : i.2.2.2.2.size ≤ n + 1) : (bitEncode t).length ≤ n * (2 * (3 * n + 2) + 1) := by
  have hsub : (visits i t).map Prod.fst ⊆ List.range i.1 := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (ht.2 a ha).1
  have hl := ((distinct i ht).subperm hsub).length_le
  rw [List.length_map, visits, List.length_cons, List.length_range] at hl
  refine list_bound (by omega) fun a ha => ?_
  have hc : a.1 < n := ((ht.2 a (List.mem_cons_of_mem _ ha)).1).trans_le hn
  have hs := Nat.size_le.mpr (hc.trans Nat.lt_two_pow_self)
  have hd : a.2 < i.2.2.2.2 := (List.pairwise_cons.mp (decreasing i ht)).1 _
    (List.mem_map_of_mem (f := Prod.snd) ha)
  have hb := Nat.size_le_size hd.le
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem certificate_bound {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    {ts : List Tour} (h : Covers i ts) (hl : ts.length ≤ i.1) :
    (bitEncode ((List.range i.1).tail, ts)).length ≤ 12 * (x.length + 1) ^ 3 := by
  have hn : i.1 ≤ x.length := hw.1.1 ▸ decoded_middle_list_length_le hx
  have hb : i.2.2.2.2.size ≤ x.length + 1 := by
    have hk : decodeNat (afterFrame (limits x)) = i.2.2.2.2 := Option.some.inj
      (decode_pair_fields (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2).2
    rw [← hk, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans ((length_afterFrame_le _).trans (length_afterFrame_le x)))) _)
  have hc := bounded_nat_list_encode_length_le (List.range i.1).tail x.length
    (by rw [List.length_tail, List.length_range]; omega)
    (fun _ ha => (List.mem_range.mp (List.mem_of_mem_tail ha)).trans_le hn)
  have ht := list_bound (hl.trans hn) (fun t hmem => tour_bound i (h.2.1 t hmem) hn hb)
  change (delimit (bitEncode (List.range i.1).tail) ++ bitEncode ts).length ≤ _
  rw [List.length_append, length_delimit]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1) ht).trans ?_
  ring_nf
  omega

/-- **METRIC TRAVELING K-SALESPERSON belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricTravelingKSalesperson_mem_NP :
    metricTravelingKSalespersonDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MetricTravelingKSalespersonInstance) x with
  | none => simp [metricTravelingKSalespersonDec, hx, verify]
  | some i =>
    simp only [metricTravelingKSalespersonDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ts, h, hl⟩ := complete i hw hf
      refine ⟨bitEncode ((List.range i.1).tail, ts), by simpa using certificate_bound i hx hw h hl,
        ?_⟩
      have hd := bitDecode_bitEncode ((List.range i.1).tail, ts)
      simp only [verify, hx, hd, Option.isSome_some, Bool.true_and, check_iff i hx hd]
      have hn : 0 < i.1 := Nat.zero_lt_of_lt hw.1.2.2.1
      exact ⟨List.cons_head?_tail (by simp [List.head?_range, hn.ne']), hw, h⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨cs, ts⟩ := c
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check_iff i hx hw] at hv
        exact ⟨hv.2.1, sound i hv.2.2⟩

end MetaMathlibExt.Complexity.NPComplete.MetricTravelingKSalesperson
