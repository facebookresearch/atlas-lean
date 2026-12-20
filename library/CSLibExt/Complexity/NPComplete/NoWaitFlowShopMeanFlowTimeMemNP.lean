/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Disjoint

/-!
# NO-WAIT FLOW-SHOP MEAN FLOW TIME belongs to NP

A row records a decreasing job tag, the sum of the remaining completion times (including
this one), this job's completion time and its list of start/end pairs. Adjacent entries check
both the no-wait condition and the suffix sums. Comparing all pairs of differently tagged rows
checks separation, including distinct starts for zero-duration tasks. The loops run over frames,
not over binary counters: in particular an empty shop needs no rows, however large `m` is.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory NoWaitFlowShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Slot := ℕ × ℕ
private abbrev Row := ℕ × ℕ × ℕ × List Slot
private abbrev Input := NoWaitFlowShopSchedulingInstance × List Row

private def Across {α β : Type} [Inhabited α] [Inhabited β] (xs : List α) (ys : List β)
    (P : α × β → Prop) : Prop :=
  xs.length = ys.length ∧ ∀ i < xs.length, P (xs.getD i default, ys.getD i default)

private def Steps {α : Type} [Inhabited α] (xs : List α) (z : α) (P : α × α → Prop) : Prop :=
  ∀ i < xs.length, P (xs.getD i default, xs.getD (i + 1) z)

private def Local (q : List ℕ × Row) : Prop :=
  Across q.1 q.2.2.2.2 (fun t => t.2.1 + t.1 = t.2.2) ∧
  Steps q.2.2.2.2 (q.2.2.2.1, 0) (fun t => t.1.2 = t.2.1)

private def Separate (q : Row × Row) : Prop :=
  q.1.1 = q.2.1 ∨ Across q.1.2.2.2 q.2.2.2.2 (fun t =>
    t.1.1 ≠ t.2.1 ∧ (t.1.1 < t.2.1 → t.1.2 ≤ t.2.1))

private def Valid (q : Input) : Prop :=
  0 < q.1.1 ∧ 0 < q.1.2.2 ∧
  (∀ r ∈ q.2, r.2.2.2.length = q.1.1 ∧ r.2.1 ≤ q.1.2.2 ∧ ∀ t ∈ r.2.2.2, t.2 ≤ q.1.2.2) ∧
  Across q.1.2.1 q.2 Local ∧
  Steps q.2 (0, 0, 0, []) (fun r => r.2.1 < r.1.1 ∧ r.1.2.2.1 + r.2.2.1 = r.1.2.1) ∧
  ∀ a ∈ q.2, ∀ b ∈ q.2, Separate (a, b)

/-! ### Polynomial checks on fields, including noncanonical encodings -/

private abbrev Word := List Bool

private def Reads {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ u : Word → Word, IsPolyTime u ∧ ∀ w a, bitDecode w = some a → bitDecode (u w) = some (f a)

private def Tests {α : Type} [BitstringEncoding α] (P : α → Prop) : Prop :=
  ∃ u : Word → Bool, IsPolyTime u ∧ ∀ w a, bitDecode w = some a → (u w = true ↔ P a)

section Fields

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem pack_decode {x y : Word} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some c, some d => some (c, d)
      | _, _ => none) = _
  rw [undelimit_delimit]; simp [hx, hy]

private theorem left : Reads (Prod.fst : α × β → α) :=
  ⟨_, polyFirstFrame, fun _ _ h => (decode_pair_fields h).1⟩

private theorem right : Reads (Prod.snd : α × β → β) :=
  ⟨_, polyAfterFrame, fun _ _ h => (decode_pair_fields h).2⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hu, h⟩ := hf
  exact ⟨_, hu.comp polyFirstFrame, fun w a hw => (decode_pair_fields (h w a hw)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hu, h⟩ := hf
  exact ⟨_, hu.comp polyAfterFrame, fun w a hw => (decode_pair_fields (h w a hw)).2⟩

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, k⟩ := hg
  exact ⟨_, polyPack hu hv, fun w a hw => pack_decode (h w a hw) (k w a hw)⟩

private theorem fixed (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Tests.and {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∧ Q a := by
  obtain ⟨_, hu, h⟩ := hp
  obtain ⟨_, hv, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hu hv, fun w a hw => by
    simp only [Bool.and_eq_true, h w a hw, k w a hw]⟩

private theorem Tests.or {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∨ Q a := by
  obtain ⟨_, hu, h⟩ := hp
  obtain ⟨_, hv, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hu hv, fun w a hw => by
    simp only [Bool.or_eq_true, h w a hw, k w a hw]⟩

private theorem Tests.neg {P : α → Prop} (hp : Tests P) : Tests fun a => ¬ P a := by
  obtain ⟨_, hu, h⟩ := hp
  exact ⟨_, polyNotB hu, fun w a hw => by simp [← h w a hw]⟩

variable {f g k : α → ℕ}

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests fun a => f a < g a := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, l⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun w a hw => by
    rw [decide_eq_true_eq, Option.some.inj (h w a hw), Option.some.inj (l w a hw)]⟩

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests fun a => f a = g a := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, l⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun w a hw => by
    rw [decide_eq_true_eq, Option.some.inj (h w a hw), Option.some.inj (l w a hw)]⟩

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Tests fun a => f a ≤ g a := by
  simpa only [not_lt] using (hg.lt hf).neg

-- A two-item SUBSET SUM instance, with both items selected.
private theorem addTest (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Tests fun a => f a + g a = k a := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, l⟩ := hg
  obtain ⟨t, ht, m⟩ := hk
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs := polyPack (ht.comp hn)
    (polyPack (hu.comp hn) ((hv.comp hn).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair hs (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck, fun w a hw => ?_⟩
  have norm {p : Word} {n : ℕ} (hp : bitDecode p = some n) :
      Cslib.Complexity.FramedCNF.normalizeNat p = encodeNat n := by
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hp]
  simp only [Function.comp_apply, norm (h w a hw), norm (l w a hw), norm (m w a hw)]
  have he : delimit (encodeNat (k a)) ++ (delimit (encodeNat (f a)) ++ delimit (encodeNat (g a))) =
      Cslib.Complexity.Karp.encodeSS [f a, g a] (k a) := by simp [Cslib.Complexity.Karp.encodeSS]
  rw [he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem lengthTest {xs : α → List β} (hx : Reads xs) (hf : Reads f) :
    Tests fun a => (xs a).length = f a := by
  obtain ⟨_, hu, h⟩ := hx
  obtain ⟨_, hv, l⟩ := hf
  exact ⟨_, polyFrameCountEq hv hu, fun w a hw => by
    rw [frameCountEq_decode (h w a hw), Option.some.inj (l w a hw), decide_eq_true_eq]⟩

private theorem each {c : α → γ} {xs : α → List β} {P : γ × β → Prop}
    (hc : Reads c) (hx : Reads xs) (hp : Tests P) :
    Tests fun a => ∀ b ∈ xs a, P (c a, b) := by
  classical
  obtain ⟨u, hu, h⟩ := hc
  obtain ⟨v, hv, l⟩ := hx
  obtain ⟨t, ht, m⟩ := hp
  refine ⟨_, polyAllF (P := fun r s => t (delimit r ++ s))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hu hv, fun w a hw => ?_⟩
  rw [allF_decode (l w a hw) (Q := fun b => decide (P (c a, b))) (fun s b hb =>
    Bool.eq_iff_iff.mpr ((m _ _ (pack_decode (h w a hw) hb)).trans decide_eq_true_iff.symm))]
  simp

private theorem acrossTest [Inhabited β] [Inhabited γ] {xs : α → List β} {ys : α → List γ}
    {P : β × γ → Prop} (hx : Reads xs) (hy : Reads ys) (hp : Tests P) :
    Tests fun a => Across (xs a) (ys a) P := by
  classical
  obtain ⟨u, hu, h⟩ := hx
  obtain ⟨v, hv, l⟩ := hy
  obtain ⟨t, ht, m⟩ := hp
  refine ⟨_, polyAll2 (P := fun _ r s => t (delimit r ++ s))
    ((polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp ht)
    (polyConst []) hu hv, fun w a hw => ?_⟩
  rw [all2_decode (h w a hw) (l w a hw) (Q := fun b d => decide (P (b, d))) (fun r s b d hb hd =>
    Bool.eq_iff_iff.mpr ((m _ _ (pack_decode hb hd)).trans decide_eq_true_iff.symm))]
  simp only [Across, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun he => ⟨fun H i hi => ?_, fun H p hp => ?_⟩
  · have hz : i < ((xs a).zip (ys a)).length := by simp [← he, hi]
    simpa only [List.getElem_zip, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (he ▸ hi : i < (ys a).length)] using H _ (List.getElem_mem hz)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, lt_min_iff] at hi
    simpa only [List.getElem_zip, List.getD_eq_getElem _ _ hi.1,
      List.getD_eq_getElem _ _ hi.2] using H i hi.1

-- Including the sentinel before dropping the first frame also handles empty lists.
private theorem shifted {xs : α → List β} {z : α → β} (hx : Reads xs) (hz : Reads z) :
    Reads fun a => (xs a ++ [z a]).tail := by
  obtain ⟨u, hu, h⟩ := hx
  obtain ⟨v, hv, l⟩ := hz
  refine ⟨_, (StreamScan.polyAppend hu (hv.comp StreamScan.polyDelimit)).comp polyAfterFrame,
    fun w a hw => ?_⟩
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (h w a hw)
  have ht := List.rel_append (List.mapM_eq_some_iff_forall₂.mp hm)
    (List.Forall₂.cons (l w a hw) List.Forall₂.nil)
  have he : u w ++ delimit (v w) = ((bs ++ [v w]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks (afterFrame (u w ++ delimit (v w)))).bind (List.mapM bitDecode) = _
  rw [he]
  suffices ∀ (ps : List Word) (ds : List β),
      List.Forall₂ (fun p d => bitDecode p = some d) ps ds →
      (undelimitBlocks (afterFrame (ps.map delimit).flatten)).bind (List.mapM bitDecode) =
        some ds.tail from this _ _ ht
  intro ps ds hp
  cases hp with
  | nil => rfl
  | cons _ ht =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit,
      undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem stepsTest [Inhabited β] {xs : α → List β} {z : α → β} {P : β × β → Prop}
    (hx : Reads xs) (hz : Reads z) (hp : Tests P) : Tests fun a => Steps (xs a) (z a) P := by
  have e (a : α) : Across (xs a) (xs a ++ [z a]).tail P ↔ Steps (xs a) (z a) P := by
    simp only [Across, List.length_tail, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, true_and, Steps]
    apply forall_congr'; intro i
    apply forall_congr'; intro hi
    have h : (xs a ++ [z a]).tail.getD i default = (xs a).getD (i + 1) (z a) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_tail]
      by_cases hlt : i + 1 < (xs a).length
      · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
          List.getD_eq_getElem _ _ hlt]; rfl
      · have he : i + 1 = (xs a).length := by omega
        rw [List.getElem?_append_right (by omega), List.getD_eq_default _ _ (by omega), he]
        simp
    rw [h]
  exact (funext fun a => propext (e a)) ▸ acrossTest hx (shifted hx hz) hp

end Fields

private theorem localTest : Tests Local := by
  have s : Reads (Prod.snd : List ℕ × Row → Row) := right
  have t : Reads (Prod.snd : ℕ × Slot → Slot) := right
  have u : Reads (Prod.fst : Slot × Slot → Slot) := left
  exact (acrossTest left s.snd.snd.snd (addTest t.fst left t.snd)).and
    (stepsTest s.snd.snd.snd (s.snd.snd.fst.pair (fixed 0)) (u.snd.eq right.fst))

private theorem separateTest : Tests Separate := by
  have a : Reads (Prod.fst : Slot × Slot → Slot) := left
  have b : Reads (Prod.snd : Slot × Slot → Slot) := right
  have h : Tests (fun t : Slot × Slot => t.1.1 < t.2.1 → t.1.2 ≤ t.2.1) := by
    simpa only [imp_iff_not_or] using (a.fst.lt b.fst).neg.or (a.snd.le b.fst)
  have r : Reads (Prod.fst : Row × Row → Row) := left
  have s : Reads (Prod.snd : Row × Row → Row) := right
  exact (r.fst.eq s.fst).or
    (acrossTest r.snd.snd.snd s.snd.snd.snd ((a.fst.eq b.fst).neg.and h))

private theorem validTest : Tests Valid := by
  have i : Reads (Prod.fst : Input → NoWaitFlowShopSchedulingInstance) := left
  have rs : Reads (Prod.snd : Input → List Row) := right
  have r : Reads (Prod.fst : Row × Row → Row) := left
  have s : Reads (Prod.snd : Row × Row → Row) := right
  have h : Tests fun p : NoWaitFlowShopSchedulingInstance × Row =>
      p.2.2.2.2.length = p.1.1 ∧ p.2.2.1 ≤ p.1.2.2 ∧ ∀ t ∈ p.2.2.2.2, t.2 ≤ p.1.2.2 := by
    have j : Reads (Prod.fst : NoWaitFlowShopSchedulingInstance × Row → _) := left
    have b : Reads (Prod.snd : NoWaitFlowShopSchedulingInstance × Row → _) := right
    have t : Reads (Prod.snd : ℕ × Slot → Slot) := right
    exact (lengthTest b.snd.snd.snd j.fst).and ((b.snd.fst.le j.snd.snd).and
      (each j.snd.snd b.snd.snd.snd (t.snd.le left)))
  have rows : Reads (Prod.fst : List Row × Row → List Row) := left
  exact ((fixed 0).lt i.fst).and <| ((fixed 0).lt i.snd.snd).and <|
    (each i rs h).and <| (acrossTest i.snd.fst rs localTest).and <|
    (stepsTest rs (fixed (0, 0, 0, []))
      ((s.fst.lt r.fst).and (addTest r.snd.snd.fst s.snd.fst r.snd.fst))).and
    (each rs rs (each right rows separateTest))

/-! ### Recovering the schedule -/

private theorem advance {n : ℕ} {P : ℕ → ℕ → Prop} (trans : ∀ a b c, b < n → P a b → P b c → P a c)
    (step : ∀ i, i + 1 < n → P i (i + 1)) {i j : ℕ} (h : i < j) (hj : j < n) : P i j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i; exact step j hj
    exact trans i j _ (by omega) (ih (by omega) (by omega)) (step j hj)

private theorem total_le (rs : List Row) (K : ℕ) (hb : ∀ r ∈ rs, r.2.1 ≤ K)
    (hs : ∀ j < rs.length, (rs.getD j default).2.2.1 + (rs.getD (j + 1) default).2.1 =
      (rs.getD j default).2.1) :
    ∑ j ∈ Finset.range rs.length, (rs.getD j default).2.2.1 ≤ K := by
  have aux (n : ℕ) (hn : n ≤ rs.length) :
      (∑ j ∈ Finset.range n, (rs.getD j default).2.2.1) + (rs.getD n default).2.1 =
        (rs.getD 0 default).2.1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Nat.add_assoc, hs n hn, ih (by omega)]
  have h := aux rs.length le_rfl
  by_cases he : 0 < rs.length
  · have h0 := hb _ (List.getElem_mem he)
    rw [List.getD_eq_getElem _ _ he] at h
    omega
  · simp [show rs.length = 0 by omega]

private theorem sound {m K : ℕ} {jobs : List (List ℕ)} {rs : List Row}
    (h : Valid ((m, jobs, K), rs)) :
    WellFormed (m, jobs, K) ∧ NoWaitFlowShopMeanFlowTimeFeasible (m, jobs, K) := by
  obtain ⟨hm, hK, bounds, ⟨hn, loc⟩, step, sep⟩ := h
  dsimp only at hm hK bounds hn loc step sep
  let row (j : ℕ) := rs.getD j default
  let slot (j p : ℕ) := (row j).2.2.2.getD p default
  have mem (j : ℕ) (hj : j < jobs.length) : row j ∈ rs := by
    unfold row
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have len (j : ℕ) (hj : j < jobs.length) : (row j).2.2.2.length = m := (bounds _ (mem j hj)).1
  have jl (j : ℕ) (hj : j < jobs.length) : (jobs.getD j []).length = m :=
    (loc j hj).1.1.trans (len j hj)
  let σ (p : Fin m) (j : Fin jobs.length) := (slot j p).1
  have finish (p : Fin m) (j : Fin jobs.length) :
      σ p j + taskLength (m, jobs, K) p j = (slot j p).2 := by
    have hp : p.val < (jobs.getD j []).length := by rw [jl j j.isLt]; exact p.isLt
    have e := (loc j j.isLt).1.2 p hp
    change σ p j + (jobs.getD j []).getD p 0 = _ at e
    rw [List.getD_eq_getElem _ _ j.isLt] at e
    exact e
  have next (j : Fin jobs.length) (p : Fin m) : (slot j p).2 =
      ((row j).2.2.2.getD (p.val + 1) ((row j).2.2.1, 0)).1 :=
    (loc j j.isLt).2 p (show p.val < (row j).2.2.2.length by rw [len j j.isLt]; exact p.isLt)
  have wait (j : Fin jobs.length) (p q : Fin m) (e : q.val = p.val + 1) :
      σ q j = σ p j + taskLength (m, jobs, K) p j := by
    rw [finish, next, ← e]
    change ((row j).2.2.2.getD q default).1 = _
    have hq : q.val < (row j).2.2.2.length := by rw [len j j.isLt]; exact q.isLt
    rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hq]
  have tags {a b : ℕ} (hab : a < b) (hb : b < jobs.length) : (row b).1 < (row a).1 :=
    advance (n := jobs.length) (P := fun i j => (row j).1 < (row i).1)
      (fun _ _ _ _ u v => lt_trans v u) (fun i hi => (step i (by omega)).1) hab hb
  have pair (p : Fin m) (j k : Fin jobs.length) (hne : j ≠ k) :
      σ p j ≠ σ p k ∧ (σ p j < σ p k → (slot j p).2 ≤ σ p k) := by
    rcases sep _ (mem j j.isLt) _ (mem k k.isLt) with he | hpair
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ((tags hlt k.isLt).ne' he).elim
      · exact ((tags hgt j.isLt).ne he).elim
    exact hpair.2 p (by change p.val < (row j).2.2.2.length; rw [len j j.isLt]; exact p.isLt)
  have order (j : Fin jobs.length) (p q : Fin m) (hlt : p < q) : (slot j p).2 ≤ σ q j := by
    refine advance (n := m) (P := fun a b => (slot j a).2 ≤ (slot j b).1) ?_ ?_ hlt q.isLt
    · intro a b c hb hab hbc
      have mid : (slot j b).1 ≤ (slot j b).2 := (finish ⟨b, hb⟩ j) ▸ Nat.le_add_right _ _
      exact hab.trans (mid.trans hbc)
    · intro a ha
      exact le_of_eq ((finish ⟨a, by omega⟩ j).symm.trans
        (wait j ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl).symm)
  refine ⟨⟨hm, ?_, hK⟩, σ, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, wait, ?_⟩
  · intro job hjob
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hjob
    simpa only [List.getD_eq_getElem _ _ hj] using jl j hj
  · intro p j k he
    exact by_contra fun hne => (pair p j k hne).1 he
  · intro p j k hlt
    rw [finish]
    exact (pair p k j (fun e => by subst k; exact lt_irrefl _ hlt)).2 hlt
  · intro j p q hpq
    rw [finish, finish, Set.Ico_disjoint_Ico]
    rcases lt_or_gt_of_ne hpq with hl | hg
    · exact (min_le_left ..).trans ((order j p q hl).trans (le_max_right ..))
    · exact (min_le_right ..).trans ((order j q p hg).trans (le_max_left ..))
  · intro p j
    rw [finish]
    apply (bounds _ (mem j j.isLt)).2.2
    unfold slot
    rw [List.getD_eq_getElem _ _ (by rw [len j j.isLt]; exact p.isLt)]
    exact List.getElem_mem _
  · exact fun j p q e => (wait j p q e).ge
  · intro p hp
    have he (j : Fin jobs.length) : σ p j + taskLength (m, jobs, K) p j = (row j).2.2.1 := by
      rw [finish, next, List.getD_eq_default _ _ (by rw [len j j.isLt, hp])]
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => (row j).2.2.1), hn]
    exact total_le rs K (fun r hr => (bounds r hr).2.1) (fun j hj => (step j hj).2)

/-! ### Constructing short certificates -/

private def remaining {n : ℕ} (f : Fin n → ℕ) (j : ℕ) : ℕ :=
  ∑ k, if j ≤ k.val then f k else 0

private theorem remaining_step {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    f j + remaining f (j.val + 1) = remaining f j := by
  have e : f j = ∑ k : Fin n, if j = k then f k else 0 := by simp
  unfold remaining
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> omega

private theorem ofFn_at {n : ℕ} {α : Type} (f : Fin n → α) (i : ℕ) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by simp [h]

private def Small (n K : ℕ) (r : Row) : Prop :=
  r.1 ≤ n ∧ r.2.1 ≤ K ∧ r.2.2.1 ≤ K ∧ ∀ t ∈ r.2.2.2, t.1 ≤ K ∧ t.2 ≤ K

private theorem complete {m K : ℕ} {jobs : List (List ℕ)} (hw : WellFormed (m, jobs, K))
    (hf : NoWaitFlowShopMeanFlowTimeFeasible (m, jobs, K)) :
    ∃ rs, Valid ((m, jobs, K), rs) ∧ ∀ r ∈ rs, Small jobs.length K r := by
  obtain ⟨hm, hl, hK⟩ := hw
  obtain ⟨σ, ⟨⟨inj, order, _, bound⟩, _⟩, wait, sum⟩ := hf
  dsimp only at hm hl hK σ inj order bound wait sum
  let last : Fin m := ⟨m - 1, by omega⟩
  have elast : last.val + 1 = m := by unfold last; simp; omega
  let finish (j : Fin jobs.length) (p : Fin m) := σ p j + taskLength (m, jobs, K) p j
  let C (j : Fin jobs.length) := finish j last
  let slots (j : Fin jobs.length) := List.ofFn fun p => (σ p j, finish j p)
  let row (j : Fin jobs.length) : Row := (jobs.length - j.val, remaining C j, C j, slots j)
  have remK (j : Fin jobs.length) : remaining C j ≤ K := by
    refine le_trans ?_ (sum last elast)
    exact Finset.sum_le_sum fun k _ => by dsimp [C, finish]; split <;> simp
  have small (r : Row) (hr : r ∈ List.ofFn row) : Small jobs.length K r := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨Nat.sub_le .., remK j, bound last j, fun t ht => ?_⟩
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨(Nat.le_add_right ..).trans (bound p j), bound p j⟩
  refine ⟨List.ofFn row, ⟨hm, hK, ?_, ⟨by simp, ?_⟩, ?_, ?_⟩, small⟩
  · intro r hr
    have h := small r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨List.length_ofFn, h.2.1, fun t ht => (h.2.2.2 t ht).2⟩
  · intro j hj
    change Local (jobs.getD j [], (List.ofFn row).getD j default)
    rw [List.getD_eq_getElem _ _ hj, ofFn_at _ _ _ hj]
    have hjl : jobs[j].length = m := hl _ (List.getElem_mem hj)
    change Across jobs[j] (slots ⟨j, hj⟩) _ ∧ Steps (slots ⟨j, hj⟩) _ _
    refine ⟨⟨by simp [slots, hjl], ?_⟩, ?_⟩
    · intro p hp
      have hpm : p < m := by omega
      unfold slots
      rw [ofFn_at _ _ _ hpm]
      rfl
    · intro p hp
      simp only [slots, List.length_ofFn] at hp
      unfold slots
      rw [ofFn_at _ _ _ hp]
      by_cases h : p + 1 < m
      · rw [ofFn_at _ _ _ h]
        exact (wait ⟨j, hj⟩ ⟨p, hp⟩ ⟨p + 1, h⟩ rfl).symm
      · rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)]
        have e : (⟨p, hp⟩ : Fin m) = last := Fin.ext (by simp; omega)
        exact congrArg (finish ⟨j, hj⟩) e
  · intro j hj
    simp only [List.length_ofFn] at hj
    rw [ofFn_at _ _ _ hj]
    have hstep := remaining_step C ⟨j, hj⟩
    by_cases h : j + 1 < jobs.length
    · rw [ofFn_at _ _ _ h]
      exact ⟨show jobs.length - (j + 1) < jobs.length - j by omega, hstep⟩
    · rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)]
      have e : remaining C (j + 1) = 0 := Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)
      exact ⟨show 0 < jobs.length - j by omega, by simpa only [e] using hstep⟩
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    by_cases e : j = k
    · subst k; exact Or.inl rfl
    right
    change Across (slots j) (slots k) _
    refine ⟨by simp [slots], ?_⟩
    intro p hp
    simp only [slots, List.length_ofFn] at hp
    unfold slots
    rw [ofFn_at _ _ _ hp, ofFn_at _ _ _ hp]
    exact ⟨fun he => e (inj ⟨p, hp⟩ he), order ⟨p, hp⟩ k j⟩

/-- If the encoding of every entry of a list has at most `B` bits, the list encoding costs
at most `2 * B + 1` bits per entry, including framing. -/
public theorem size_list {α : Type} [BitstringEncoding α] (xs : List α) (B : ℕ)
    (hb : ∀ a ∈ xs, (bitEncode a).length ≤ B) :
    (bitEncode xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => simp [show bitEncode ([] : List α) = [] from rfl]
  | cons a xs ih =>
    have ha := hb a (by simp)
    have ht := ih fun b h => hb b (List.mem_cons_of_mem _ h)
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length]
    omega

private theorem size_field {α : Type} [BitstringEncoding α] (a : ℕ) (b : α) :
    (bitEncode (a, b)).length = 2 * a.size + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]

-- A row has three numeric fields and at most |x| start/end pairs. Only nonempty job lists
-- require a bound on the number of processors.
private theorem short {x : Word} {m K : ℕ} {jobs : List (List ℕ)} {rs : List Row}
    (hx : bitDecode x = some (m, jobs, K)) (hv : Valid ((m, jobs, K), rs))
    (hs : ∀ r ∈ rs, Small jobs.length K r) :
    (bitEncode rs).length ≤ x.length * (2 * (6 * (x.length + 1) + 3 +
      x.length * (6 * (x.length + 1) + 3)) + 1) := by
  have hj := decoded_middle_list_length_le hx
  have hn : jobs.length = rs.length := hv.2.2.2.1.1
  have hk : K.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, _, h⟩ := decoded_pair_parts hx
    obtain ⟨c, d, rfl, _, hd⟩ := decoded_pair_parts h
    rw [← show decodeNat d = K from Option.some.inj hd, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    refine (Cslib.Complexity.FramedCNF.length_normalizeNat_le d).trans ?_
    simp only [List.length_append]; omega
  refine le_trans (size_list rs (6 * (x.length + 1) + 3 + x.length * (6 * (x.length + 1) + 3)) ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro r hr
  have hm : r.2.2.2.length ≤ x.length := by
    rw [(hv.2.2.1 r hr).1]
    have hne : jobs ≠ [] := by
      have hpos := List.length_pos_of_mem hr
      exact List.ne_nil_of_length_pos (by omega)
    obtain ⟨a, b, rfl, _, h⟩ := decoded_pair_parts hx
    obtain ⟨c, d, rfl, hc, _⟩ := decoded_pair_parts h
    have hsum := sum_le_of_decode List.length (fun _ _ he => decoded_list_length_le he) hc
    have hmem := List.head_mem hne
    have hlen := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hmem)
    have he : (jobs.head hne).length = m := (sound hv).1.2.1 _ hmem
    rw [he] at hlen
    change m ≤ _
    simp only [List.length_append, length_delimit]; omega
  obtain ⟨htag, hsum, hlast, hslot⟩ := hs r hr
  have tag : r.1.size ≤ x.length + 1 :=
    Nat.size_le.mpr (lt_trans (Nat.lt_succ_of_le (htag.trans hj)) (Nat.lt_two_pow_self))
  have sums := (Nat.size_le_size hsum).trans hk
  have last := (Nat.size_le_size hlast).trans hk
  have cells : (bitEncode r.2.2.2).length ≤ x.length * (6 * (x.length + 1) + 3) := by
    refine le_trans (size_list _ (3 * (x.length + 1) + 1) ?_) (Nat.mul_le_mul hm (by omega))
    intro t ht
    have u := (Nat.size_le_size (hslot t ht).1).trans hk
    have v := (Nat.size_le_size (hslot t ht).2).trans hk
    rw [size_field t.1 t.2, BinaryNatEncoding.length_bitEncode]
    omega
  rw [size_field r.1 r.2, size_field r.2.1 r.2.2, size_field r.2.2.1 r.2.2.2]
  omega

/-! ### Membership on the original bit strings -/

private theorem verifier : ∃ V : Word × Word → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i rs, bitDecode x = some i ∧ bitDecode w = some rs ∧ Valid (i, rs) := by
  obtain ⟨test, ht, spec⟩ := validTest
  let V (q : Word × Word) := (bitDecode (α := NoWaitFlowShopSchedulingInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && test (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have hn := polyDecodable_nat
    have hi : PolyDecodable NoWaitFlowShopSchedulingInstance :=
      polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn)
    have htapes := polyDecodable_list (polyDecodable_prod hn hn)
    have hr : PolyDecodable (List Row) := polyDecodable_list
      (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn htapes)))
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have decodes := IsPolyTime.combine Bool.and (hi _ hx) (hr _ hw)
    refine polyFromRaw (IsPolyTime.combine Bool.and decodes ((polyPack hx hw).comp ht)) fun q => ?_
    have he : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
    simp only [V, Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    cases hx : bitDecode (α := NoWaitFlowShopSchedulingInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := List Row) w with
      | none => simp [V, hw]
      | some rs => simp [V, hx, hw, spec _ _ (pack_decode hx hw)]

/-- **NO-WAIT FLOW-SHOP MEAN FLOW TIME belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem noWaitFlowShopMeanFlowTime_mem_NP :
    noWaitFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := verifier
  let X : Polynomial ℕ := Polynomial.X
  let B := Polynomial.C 6 * (X + 1) + Polynomial.C 3
  refine ⟨X * (Polynomial.C 2 * (B + X * B) + 1), V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := NoWaitFlowShopSchedulingInstance) x with
  | none => simp [noWaitFlowShopMeanFlowTimeDec, hx, spec]
  | some i =>
    obtain ⟨m, jobs, K⟩ := i
    simp only [noWaitFlowShopMeanFlowTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hv, hs⟩ := complete hw hf
      exact ⟨bitEncode rs, by simpa [B, X] using short hx hv hs,
        (spec _ _).mpr ⟨_, _, hx, bitDecode_bitEncode rs, hv⟩⟩
    · rintro ⟨w, _, hv⟩
      obtain ⟨i, rs, hi, _, h⟩ := (spec _ _).mp hv
      rw [hx] at hi
      cases hi
      exact sound h

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime
