/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Range

/-!
# Two processors, chains and a unit resource: membership in NP

The certificate supplies the task count, the increasing list of all indices, and the start
times in task order. Checking adjacent indices, including a final sentinel equal to the task
count, lets us use frame loops to quantify over tasks. We never enumerate the binary deadline:
a processor overload has three simultaneous witnesses and a resource overload has two.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open ResourceConstrainedScheduling (Task req bound running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance Prec PrecedenceFeasible)

/-! ### Checking predicates on decoded data

The input of each loop body is a pair of the old context and one list element. We track
successful decoding, not equality with a canonical encoding: natural payloads need not be
canonical. The outer verifier checks decodability separately.
-/

private def Reads {Γ α : Type} [BitstringEncoding Γ] [BitstringEncoding α] (f : Γ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x v, bitDecode x = some v → bitDecode (g x) = some (f v)

private def Tests {Γ : Type} [BitstringEncoding Γ] (P : Γ → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x v, bitDecode x = some v → (g x = true ↔ P v)

private theorem polySelf : IsPolyTime (fun x : Bits => x) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private theorem pairDecode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some c, some d => some (c, d)
      | _, _ => none) = _
  simp [hx, hy]

section
variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private theorem contextRead (Γ : Type) [BitstringEncoding Γ] : Reads (fun v : Γ => v) :=
  ⟨_, polySelf, fun _ _ h => h⟩

private theorem lit (n : ℕ) : Reads (fun _ : Γ => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Reads.fst {f : Γ → α × β} (h : Reads f) : Reads (fun v => (f v).1) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x v hx => (decode_pair_fields (hs x v hx)).1⟩

private theorem Reads.snd {f : Γ → α × β} (h : Reads f) : Reads (fun v => (f v).2) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x v hx => (decode_pair_fields (hs x v hx)).2⟩

private theorem Reads.up {f : Γ → α} (h : Reads f) (β : Type) [BitstringEncoding β] :
    Reads (fun v : Γ × β => f v.1) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => hs _ _ (decode_pair_fields hx).1⟩

private theorem Reads.get {f : Γ → List α} {j : Γ → ℕ} (h : Reads f) (hj : Reads j) (d : α) :
    Reads (fun v => (f v).getD (j v) d) := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨k, hk, ht⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst (bitEncode d)), ?_⟩
  intro x v hx
  have he : decodeNat (k x) = j v := Option.some.inj (ht x v hx)
  dsimp only
  rw [frameLt_decode (hs x v hx), ← he]
  by_cases hl : decodeNat (k x) < (f v).length
  · simp only [hl, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (hs x v hx) hl
  · simp [hl]

private theorem Reads.eq {f g : Γ → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun v => f v = g v) := by
  obtain ⟨a, ha, sa⟩ := hf
  obtain ⟨b, hb, sb⟩ := hg
  refine ⟨_, polyNatEq ha hb, fun x v hx => ?_⟩
  have ea : decodeNat (a x) = f v := Option.some.inj (sa x v hx)
  have eb : decodeNat (b x) = g v := Option.some.inj (sb x v hx)
  simp [ea, eb]

private theorem Reads.lt {f g : Γ → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun v => f v < g v) := by
  obtain ⟨a, ha, sa⟩ := hf
  obtain ⟨b, hb, sb⟩ := hg
  refine ⟨_, polyNatLt ha hb, fun x v hx => ?_⟩
  have ea : decodeNat (a x) = f v := Option.some.inj (sa x v hx)
  have eb : decodeNat (b x) = g v := Option.some.inj (sb x v hx)
  simp [ea, eb]

private theorem Reads.len {f : Γ → List α} {g : Γ → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun v => (f v).length = g v) := by
  obtain ⟨a, ha, sa⟩ := hf
  obtain ⟨b, hb, sb⟩ := hg
  refine ⟨_, polyFrameCountEq hb ha, fun x v hx => ?_⟩
  have eb : decodeNat (b x) = g v := Option.some.inj (sb x v hx)
  simp [frameCountEq_decode (sa x v hx), eb]

private theorem Tests.and {P Q : Γ → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun v => P v ∧ Q v) := by
  obtain ⟨a, ha, sa⟩ := hp
  obtain ⟨b, hb, sb⟩ := hq
  exact ⟨_, combine Bool.and ha hb, fun x v hx => by simp [sa x v hx, sb x v hx]⟩

private theorem Tests.or {P Q : Γ → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun v => P v ∨ Q v) := by
  obtain ⟨a, ha, sa⟩ := hp
  obtain ⟨b, hb, sb⟩ := hq
  exact ⟨_, combine Bool.or ha hb, fun x v hx => by simp [sa x v hx, sb x v hx]⟩

private theorem Tests.neg {P : Γ → Prop} (hp : Tests P) : Tests (fun v => ¬ P v) := by
  obtain ⟨a, ha, sa⟩ := hp
  exact ⟨_, polyNotB ha, fun x v hx => by simp [← sa x v hx]⟩

private theorem Tests.imp {P Q : Γ → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun v => P v → Q v) := by
  simpa only [imp_iff_not_or] using hp.neg.or hq

private theorem Tests.all {xs : Γ → List α} {P : Γ → α → Prop} (h : Reads xs)
    (hp : Tests (fun v : Γ × α => P v.1 v.2)) : Tests (fun v => ∀ a ∈ xs v, P v a) := by
  classical
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨a, ha, sa⟩ := hp
  refine ⟨_, polyAllF (P := fun c b => a (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp ha) polySelf hg, ?_⟩
  intro x v hx
  rw [allF_decode (Q := fun y => decide (P v y)) (hs x v hx) (fun b y hy =>
    Bool.eq_iff_iff.mpr (by simp only [sa _ _ (pairDecode hx hy), decide_eq_true_eq]))]
  simp

end

/-! ### Certifying the index list -/

private theorem shiftDecode {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) (b : Bits) :
    bitDecode (afterFrame (x ++ delimit b)) = some (xs ++ [decodeNat b]).tail := by
  rw [decode_list_nat] at hx ⊢
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  have he : x ++ delimit b = ((ps ++ [b]).map delimit).flatten := by
    simp [blocks_decode_sound hp]
  rw [he, ← List.map_singleton (f := decodeNat) (a := b), ← List.map_append]
  generalize ps ++ [b] = l
  cases l with
  | nil => rfl
  | cons p l => simp [undelimitBlocks_flatten_delimit]

private theorem adjacencies (xs : List ℕ) (n : ℕ) :
    ((xs.zip (xs ++ [n]).tail).all fun p => decide (p.1 < p.2)) = true ↔
      (xs ++ [n]).IsChain (· < ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons] at ih ⊢
      exact and_congr_right fun _ => ih

private theorem Reads.range {Γ : Type} [BitstringEncoding Γ] {f : Γ → List ℕ} {g : Γ → ℕ}
    (hf : Reads f) (hg : Reads g) : Tests (fun v => f v = List.range (g v)) := by
  suffices h : Tests (fun v => (f v ++ [g v]).IsChain (· < ·)) by
    have he (xs : List ℕ) (n : ℕ) :
        (xs.length = n ∧ (xs ++ [n]).IsChain (· < ·)) ↔ xs = List.range n := by
      rw [List.isChain_iff_pairwise, List.pairwise_append]
      constructor
      · rintro ⟨hl, hp, -, hb⟩
        have hs : xs ⊆ List.range n := fun a ha => List.mem_range.mpr (hb a ha n (by simp))
        exact List.Perm.eq_of_pairwise' hp List.pairwise_lt_range
          ((List.subperm_of_subset hp.nodup hs).perm_of_length_le (by simp [hl]))
      · rintro rfl
        exact ⟨List.length_range, List.pairwise_lt_range, by simp, by simp⟩
    simpa only [he] using (hf.len hg).and h
  obtain ⟨a, ha, sa⟩ := hf
  obtain ⟨b, hb, sb⟩ := hg
  refine ⟨_, polyAll2 (P := fun _ u w => decide (decodeNat u < decodeNat w))
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) ha ((polyAppend ha (hb.comp polyDelimit)).comp polyAfterFrame), ?_⟩
  intro x v hx
  have eb : decodeNat (b x) = g v := Option.some.inj (sb x v hx)
  have hs := shiftDecode (sa x v hx) (b x)
  rw [eb] at hs
  dsimp only [Function.comp_apply]
  rw [all2_decode (Q := fun i j => decide (i < j)) (sa x v hx) hs (by
    intro p q i j hi hj
    have ei : decodeNat p = i := Option.some.inj hi
    have ej : decodeNat q = j := Option.some.inj hj
    simp [ei, ej])]
  rw [Bool.and_eq_true, decide_eq_true_eq, adjacencies]
  simp

/-! ### The finite checks -/

private abbrev Instance := PrecedenceResourceSchedulingInstance
private abbrev Cert := ℕ × List ℕ × List ℕ

private def shape (i : Instance) (n : ℕ) : Prop :=
  i.1.2.2.2.1.length = n ∧ i.1.1 = 2 ∧ i.1.2.1 = 1 ∧ i.1.2.2.1.length = 1 ∧
    bound i.1 0 = 1 ∧ (∀ r ∈ i.1.2.2.2.1, r.length = 1 ∧ r.getD 0 0 < 2) ∧
    0 < i.1.2.2.2.2 ∧ ∀ p ∈ i.2, p.1 < n ∧ p.2 < n

private def cover (i : Instance) (ids : List ℕ) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2 ∧ ∀ c ∈ ids, ¬ ((a, c) ∈ i.2 ∧ (c, b) ∈ i.2)

private def orderCheck (i : Instance) (ids : List ℕ) : Prop :=
  (∀ a ∈ ids, (a, a) ∉ i.2) ∧ ∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids,
    ((a, b) ∈ i.2 → (b, c) ∈ i.2 → (a, c) ∈ i.2) ∧
    (cover i ids a b → cover i ids a c → b = c) ∧
    (cover i ids b a → cover i ids c a → b = c)

private def slotCheck (i : Instance) (ids times : List ℕ) : Prop :=
  (∀ a ∈ ids, times.getD a 0 < i.1.2.2.2.2) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, (a, b) ∈ i.2 → times.getD a 0 < times.getD b 0) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, times.getD a 0 = times.getD b 0 →
    (i.1.2.2.2.1.getD a []).getD 0 0 = 1 → (i.1.2.2.2.1.getD b []).getD 0 0 = 1 → a = b) ∧
  ∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids, times.getD a 0 = times.getD b 0 →
    times.getD a 0 = times.getD c 0 → a = b ∨ a = c ∨ b = c

private def check (v : Instance × Cert) : Prop :=
  shape v.1 v.2.1 ∧ v.2.2.1 = List.range v.2.1 ∧ v.2.2.2.length = v.2.1 ∧
    orderCheck v.1 v.2.2.1 ∧ slotCheck v.1 v.2.2.1 v.2.2.2

section
variable {Γ : Type} [BitstringEncoding Γ] {i : Γ → Instance} {ids times : Γ → List ℕ}

private theorem testShape {n : Γ → ℕ} (hi : Reads i) (hn : Reads n) :
    Tests (fun v => shape (i v) (n v)) := by
  have r := hi.fst.snd.snd.snd.fst
  have b := hi.fst.snd.snd.fst
  unfold shape
  refine (r.len hn).and ?_
  refine (hi.fst.fst.eq (lit 2)).and ?_
  refine (hi.fst.snd.fst.eq (lit 1)).and ?_
  refine (b.len (lit 1)).and ?_
  refine ((b.get (lit 0) 0).eq (lit 1)).and ?_
  refine Tests.and (Tests.all r ?_) (((lit 0).lt hi.fst.snd.snd.snd.snd).and (Tests.all hi.snd ?_))
  · have row := (contextRead (Γ × List ℕ)).snd
    exact (row.len (lit 1)).and ((row.get (lit 0) 0).lt (lit 2))
  · have p := (contextRead (Γ × ℕ × ℕ)).snd
    exact (p.fst.lt (hn.up _)).and (p.snd.lt (hn.up _))

private theorem testArc {a b : Γ → ℕ} (hi : Reads i) (ha : Reads a) (hb : Reads b) :
    Tests (fun v => (a v, b v) ∈ (i v).2) := by
  have p := (contextRead (Γ × ℕ × ℕ)).snd
  have h := Tests.all (P := fun v e => ¬ (e.1 = a v ∧ e.2 = b v)) hi.snd
    ((p.fst.eq (ha.up _)).and (p.snd.eq (hb.up _))).neg
  have he (v : Γ) : (¬ ∀ e ∈ (i v).2, ¬ (e.1 = a v ∧ e.2 = b v)) ↔ (a v, b v) ∈ (i v).2 := by
    simp only [not_forall, not_not, exists_prop]
    exact ⟨fun ⟨⟨_, _⟩, hmem, h1, h2⟩ => by simpa only [← h1, ← h2] using hmem,
      fun hmem => ⟨_, hmem, rfl, rfl⟩⟩
  simpa only [he] using h.neg

private theorem testCover {a b : Γ → ℕ} (hi : Reads i) (hd : Reads ids)
    (ha : Reads a) (hb : Reads b) : Tests (fun v => cover (i v) (ids v) (a v) (b v)) := by
  have c := (contextRead (Γ × ℕ)).snd
  exact (testArc hi ha hb).and (Tests.all hd (((testArc (hi.up ℕ) (ha.up ℕ) c).and
    (testArc (hi.up ℕ) c (hb.up ℕ))).neg))

private theorem testOrder (hi : Reads i) (hd : Reads ids) :
    Tests (fun v => orderCheck (i v) (ids v)) := by
  unfold orderCheck
  refine Tests.and (Tests.all hd ?_) (Tests.all hd (Tests.all (hd.up ℕ)
    (Tests.all ((hd.up ℕ).up ℕ) ?_)))
  · have a := (contextRead (Γ × ℕ)).snd
    exact (testArc (hi.up ℕ) a a).neg
  · have ctx := contextRead (((Γ × ℕ) × ℕ) × ℕ)
    have a := ctx.fst.fst.snd
    have b := ctx.fst.snd
    have c := ctx.snd
    have j := ((hi.up ℕ).up ℕ).up ℕ
    have d := ((hd.up ℕ).up ℕ).up ℕ
    exact ((testArc j a b).imp ((testArc j b c).imp (testArc j a c))).and
      (((testCover j d a b).imp ((testCover j d a c).imp (b.eq c))).and
        ((testCover j d b a).imp ((testCover j d c a).imp (b.eq c))))

private theorem testSlot (hi : Reads i) (hd : Reads ids) (ht : Reads times) :
    Tests (fun v => slotCheck (i v) (ids v) (times v)) := by
  have ctx := contextRead ((Γ × ℕ) × ℕ)
  have a := ctx.fst.snd
  have b := ctx.snd
  have t := (ht.up ℕ).up ℕ
  have j := (hi.up ℕ).up ℕ
  have r := j.fst.snd.snd.snd.fst
  have ta := t.get a 0
  have tb := t.get b 0
  have c := (contextRead (((Γ × ℕ) × ℕ) × ℕ)).snd
  unfold slotCheck
  refine Tests.and (Tests.all hd ?_) (Tests.and (Tests.all hd (Tests.all (hd.up ℕ) ?_))
    (Tests.and (Tests.all hd (Tests.all (hd.up ℕ) ?_))
      (Tests.all hd (Tests.all (hd.up ℕ) (Tests.all ((hd.up ℕ).up ℕ) ?_)))))
  · exact ((ht.up ℕ).get (contextRead (Γ × ℕ)).snd 0).lt (hi.fst.snd.snd.snd.snd.up ℕ)
  · exact (testArc j a b).imp (ta.lt tb)
  · exact (ta.eq tb).imp ((((r.get a []).get (lit 0) 0).eq (lit 1)).imp
      ((((r.get b []).get (lit 0) 0).eq (lit 1)).imp (a.eq b)))
  · exact ((ta.up ℕ).eq (tb.up ℕ)).imp (((ta.up ℕ).eq ((t.up ℕ).get c 0)).imp
      (((a.up ℕ).eq (b.up ℕ)).or (((a.up ℕ).eq c).or ((b.up ℕ).eq c))))

end

private theorem testCheck : Tests check := by
  have v := contextRead (Instance × Cert)
  have n := v.snd.fst
  have d := v.snd.snd.fst
  have t := v.snd.snd.snd
  exact (testShape v.fst n).and ((d.range n).and ((t.len n).and
    ((testOrder v.fst d).and (testSlot v.fst d t))))

/-! ### Correctness -/

private theorem overRange (n : ℕ) (P : ℕ → Prop) :
    (∀ a ∈ List.range n, P a) ↔ ∀ a : Fin n, P a.val := by
  simp only [List.mem_range, Fin.forall_iff]

private theorem order_iff (i : Instance) :
    orderCheck i (List.range i.1.2.2.2.1.length) ↔
      IsStrictOrder (Task i.1) (Prec i) ∧ IsChains i := by
  simp only [orderCheck, cover, overRange, Fin.val_inj]
  constructor
  · rintro ⟨irr, h⟩
    exact ⟨{ irrefl := irr, trans := fun a b c => (h a b c).1 }, fun a b c => (h a b c).2.1,
      fun a b c => (h a b c).2.2⟩
  · rintro ⟨ho, hs, hp⟩
    exact ⟨ho.irrefl, fun a b c => ⟨ho.trans a b c, hs a b c, hp a b c⟩⟩

private theorem shape_order_iff (i : Instance) :
    (shape i i.1.2.2.2.1.length ∧ orderCheck i (List.range i.1.2.2.2.1.length)) ↔
      WellFormed i := by
  rw [order_iff]
  constructor
  · rintro ⟨⟨-, hm, hr, hl, hb, rows, hd, pairs⟩, ho, hc⟩
    refine ⟨⟨⟨by omega, by omega, hl.trans hr.symm, ?_, ?_, hd⟩, pairs, ho⟩, hm, hr, hb, hc⟩
    · obtain ⟨b, he⟩ := List.length_eq_one_iff.mp hl
      simp [bound, he] at hb
      simp [he, hb]
    · intro r h
      obtain ⟨hs, hv⟩ := rows r h
      refine ⟨hs.trans hr.symm, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      change r.getD 0 0 ≤ bound i.1 0
      omega
  · rintro ⟨⟨⟨-, -, hl, -, rows, hd⟩, pairs, ho⟩, hm, hr, hb, hc⟩
    refine ⟨⟨rfl, hm, hr, hl.trans hr, hb, ?_, hd, pairs⟩, ho, hc⟩
    intro r h
    obtain ⟨hs, hv⟩ := rows r h
    have h0 : r.getD 0 0 ≤ bound i.1 0 := hv 0 (by omega)
    exact ⟨hs.trans hr, by omega⟩

private theorem running_iff {i : Instance} (σ : Task i.1 → ℕ) (u : ℕ) (t : Task i.1) :
    t ∈ running i.1 σ u ↔ σ t = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem processors_iff (i : Instance) (σ : Task i.1 → ℕ) :
    (∀ u, (running i.1 σ u).card ≤ 2) ↔
      ∀ a b c, σ a = σ b → σ a = σ c → a = b ∨ a = c ∨ b = c := by
  simp only [← not_lt, Finset.two_lt_card_iff, running_iff (i := i)]
  constructor
  · intro h a b c hab hac
    by_contra! hn
    exact h (σ a) ⟨a, b, c, rfl, hab.symm, hac.symm, hn⟩
  · rintro h u ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    exact (h a b c (ha.trans hb.symm) (ha.trans hc.symm)).elim hab (fun e => e.elim hac hbc)

private theorem resource_iff {i : Instance} (hw : WellFormed i) (σ : Task i.1 → ℕ) :
    (∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k) ↔
      ∀ a b, σ a = σ b → req i.1 a 0 = 1 → req i.1 b 0 = 1 → a = b := by
  have hr := hw.2.2.1
  have hb := hw.2.2.2.1
  have hreq (t : Task i.1) : req i.1 t 0 ≤ 1 := by
    have hm : i.1.2.2.2.1.getD t [] ∈ i.1.2.2.2.1 := by
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact List.getElem_mem _
    rw [← hb]
    exact (hw.1.1.2.2.2.2.1 _ hm).2 0 (by omega)
  have load (u : ℕ) : (∑ t ∈ running i.1 σ u, req i.1 t 0) =
      ((running i.1 σ u).filter fun t => req i.1 t 0 = 1).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := hreq t
    split <;> omega
  rw [hr]
  simp only [Nat.lt_one_iff, forall_eq, hb, load, Finset.card_le_one, Finset.mem_filter,
    running_iff (i := i)]
  exact ⟨fun h a b he ha hb => h (σ a) a ⟨rfl, ha⟩ b ⟨he.symm, hb⟩,
    fun h _ a ha b hb => h a b (ha.1.trans hb.1.symm) ha.2 hb.2⟩

private theorem slots_iff {i : Instance} (hw : WellFormed i) (times : List ℕ)
    (σ : Task i.1 → ℕ) (ht : ∀ a, times.getD a.val 0 = σ a) :
    slotCheck i (List.range i.1.2.2.2.1.length) times ↔
      (∀ a, σ a + 1 ≤ i.1.2.2.2.2) ∧ (∀ u, (running i.1 σ u).card ≤ i.1.1) ∧
      (∀ a b, Prec i a b → σ a + 1 ≤ σ b) ∧
      ∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k := by
  rw [hw.2.1, processors_iff i, resource_iff hw]
  simp only [slotCheck, overRange, ht, Fin.val_inj, Prec, req, Nat.succ_le_iff]
  exact ⟨fun h => ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩⟩

private def witness (i : Instance) (σ : Task i.1 → ℕ) : Cert :=
  (i.1.2.2.2.1.length, List.range i.1.2.2.2.1.length, List.ofFn σ)

private theorem complete {i : Instance} (hw : WellFormed i) (hf : PrecedenceFeasible i) :
    ∃ σ : Task i.1 → ℕ, (∀ a, σ a + 1 ≤ i.1.2.2.2.2) ∧ check (i, witness i σ) := by
  obtain ⟨σ, hs⟩ := hf
  obtain ⟨ha, ho⟩ := (shape_order_iff i).mpr hw
  refine ⟨σ, hs.1, ha, rfl, List.length_ofFn, ho, (slots_iff hw (List.ofFn σ) σ ?_).mpr hs⟩
  intro a
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem sound {i : Instance} {w : Cert} (h : check (i, w)) :
    WellFormed i ∧ PrecedenceFeasible i := by
  obtain ⟨n, ids, times⟩ := w
  change shape i n ∧ ids = List.range n ∧ times.length = n ∧ orderCheck i ids ∧
    slotCheck i ids times at h
  obtain ⟨ha, rfl, -, ho, hs⟩ := h
  have he := ha.1
  subst n
  have hw := (shape_order_iff i).mp ⟨ha, ho⟩
  exact ⟨hw, _, (slots_iff hw times (fun a => times.getD a.val 0) (fun _ => rfl)).mp hs⟩

/-! ### Certificate size and input decoding -/

private theorem witness_length {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {σ : Task i.1 → ℕ} (hd : ∀ a, σ a + 1 ≤ i.1.2.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 12 * (x.length + 1) ^ 2 := by
  -- The row count is bounded by frame count. The deadline itself need not be small,
  -- but normalising its payload costs at most one extra bit.
  let n := i.1.2.2.2.1.length
  have hsize : n ≤ x.length ∧ i.1.2.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨_, _, rfl, h, _⟩ := decoded_pair_parts hx
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, d, rfl, hrows, hd'⟩ := decoded_pair_parts h
    have he : decodeNat d = i.1.2.2.2.2 := Option.some.inj hd'
    have hs : i.1.2.2.2.2.size ≤ d.length + 1 := by
      rw [← he, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    have hn : n ≤ _ := decoded_list_length_le hrows
    simp only [List.length_append, length_delimit]
    omega
  have hr := bounded_nat_list_encode_length_le (List.range n) x.length
    (by simpa using hsize.1) (fun _ h => (List.mem_range.mp h).trans_le hsize.1)
  have ht := list_nat_encode_length_le (List.ofFn σ) (x.length + 1) (by
    intro t h
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
    exact (Nat.size_le_size (Nat.le_of_succ_le (hd a))).trans hsize.2)
  have hn' : n.size ≤ x.length := (Nat.size_le.mpr n.lt_two_pow_self).trans hsize.1
  have ht' := ht.trans (Nat.mul_le_mul_right _ (List.length_ofFn.le.trans hsize.1))
  change (delimit (bitEncode n) ++ (delimit (bitEncode (List.range n)) ++
    bitEncode (List.ofFn σ))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith only [hr, ht', hn', Nat.zero_le x.length]

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  decide (∃ (i : Instance) (w : Cert),
    bitDecode q.1 = some i ∧ bitDecode q.2 = some w ∧ check (i, w))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list hl) hn))))
      (polyDecodable_list (polyDecodable_prod hn hn))
  have hw : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod hl hl)
  obtain ⟨g, hg, hcheck⟩ := testCheck
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have ha := polyFirstFrame.comp hu
  have hb := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ ha) (hw _ hb))
    ((polyPack ha hb).comp hg)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, Bool.and_eq_true, decide_eq_true_eq]
  cases hx : bitDecode (α := Instance) x with
  | none => simp
  | some i =>
    cases hy : bitDecode (α := Cert) w with
    | none => simp
    | some c => simp [hcheck _ _ (pairDecode hx hy)]

/-- **RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem resourceConstrainedSchedulingChainsUnitResource_mem_NP :
    resourceConstrainedSchedulingChainsUnitResourceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [resourceConstrainedSchedulingChainsUnitResourceDec, hx, verify]
  | some i =>
    simp only [resourceConstrainedSchedulingChainsUnitResourceDec, hx, decide_eq_true_eq,
      verify, Option.some.injEq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, hd, hc⟩ := complete hw hf
      refine ⟨bitEncode (witness i σ), ?_, i, witness i σ, rfl, bitDecode_bitEncode _, hc⟩
      simpa using witness_length hx hd
    · rintro ⟨_, -, _, w, rfl, -, hc⟩
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource
