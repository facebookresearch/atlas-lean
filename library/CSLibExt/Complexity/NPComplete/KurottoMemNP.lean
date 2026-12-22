/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KurottoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Preorder.Finite

/-!
# KUROTTO belongs to NP

A certificate lists the black cells and supplies, for every numbered circle, a discovery
order of the black cells extending from it. Every discovery must be adjacent to the circle
or to an earlier discovery. Conversely the list must be closed under taking black neighbours,
starting at the circle. Distinctness then makes the length exactly the required count.

The verifier quantifies over lists in the input or certificate, never up to an unchecked
binary clue. Its index list must contain the dimensions and the relevant list lengths,
and be closed under predecessors. We compile the bounded tests to loops on raw frames;
intermediate strings need only decode correctly, not be canonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kurotto

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le)

/-! ### Polynomial-time tests on decoded values -/

private abbrev Bits := List Bool

section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private def Reads (f : X → A) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Tests (P : X → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s x, bitDecode s = some x → (t s = true ↔ P x)

private theorem packed {s b : Bits} {x : X} {a : A} (hx : bitDecode s = some x)
    (ha : bitDecode b = some a) : bitDecode (delimit s ++ b) = some (x, a) := by
  change (match undelimit (delimit s ++ b) with
    | none => none
    | some (p, q) => match bitDecode (α := X) p, bitDecode (α := A) q with
      | some y, some c => some (y, c)
      | _, _ => none) = _
  simp [hx, ha]

private theorem Reads.root : Reads (fun x : X => x) :=
  ⟨fun s => s, polyDecode polyEncode, fun _ _ h => h⟩

private theorem Reads.const (a : A) : Reads (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.fst {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s x hx => (decode_pair_fields (h s x hx)).1⟩

private theorem Reads.snd {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s x hx => (decode_pair_fields (h s x hx)).2⟩

private theorem Reads.pair {f : X → A} {g : X → B} (h : Reads f) (k : Reads g) :
    Reads (fun x => (f x, g x)) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨_, polyPack hr hv, fun s x hx => packed (h s x hx) (k s x hx)⟩

private theorem Reads.outer {f : X → A} (h : Reads f) : Reads (fun x : X × B => f x.1) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ hx => h _ _ (decode_pair_fields hx).1⟩

private theorem Reads.get {l : X → List A} {j : X → ℕ} (h : Reads l) (k : Reads j) (d : A) :
    Reads (fun x => (l x).getD (j x) d) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  refine ⟨_, polyIte (polyFrameLt hv hr) (polyFrameAt hv hr) (polyConst (bitEncode d)), ?_⟩
  intro s x hx
  have hj : decodeNat (v s) = j x := Option.some.inj (k s x hx)
  dsimp only
  rw [frameLt_decode (h s x hx), ← hj]
  by_cases hl : decodeNat (v s) < (l x).length
  · rw [ite_eq_left (decide_eq_true hl), List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (h s x hx) hl
  · rw [ite_eq_right (by simpa using hl), List.getD_eq_default _ _ (le_of_not_gt hl)]
    exact bitDecode_bitEncode _

variable {P Q : X → Prop}

private theorem Tests.and (h : Tests P) (k : Tests Q) : Tests (fun x => P x ∧ Q x) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.and hr hv, fun s x hx => by simp [h s x hx, k s x hx]⟩

private theorem Tests.or (h : Tests P) (k : Tests Q) : Tests (fun x => P x ∨ Q x) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.or hr hv, fun s x hx => by simp [h s x hx, k s x hx]⟩

private theorem Tests.not (h : Tests P) : Tests (fun x => ¬ P x) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, polyNotB hr, fun s x hx => by simp [← h s x hx]⟩

private theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests (fun x => P x → Q x) := by
  simpa only [imp_iff_not_or] using h.not.or k

private theorem Tests.all {l : X → List A} {R : X → A → Prop} (h : Reads l)
    (k : Tests (fun z : X × A => R z.1 z.2)) : Tests (fun x => ∀ a ∈ l x, R x a) := by
  classical
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := fun s b => v (delimit s ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hid hr, ?_⟩
  intro s x hx
  rw [allF_decode (Q := fun a => decide (R x a)) (h s x hx) (fun b a ha => ?_)]
  · simp
  · exact Bool.eq_iff_iff.mpr ((k _ _ (packed hx ha)).trans decide_eq_true_iff.symm)

private theorem Tests.any {l : X → List A} {R : X → A → Prop} (h : Reads l)
    (k : Tests (fun z : X × A => R z.1 z.2)) : Tests (fun x => ∃ a ∈ l x, R x a) := by
  simpa only [not_forall, not_not, exists_prop] using
    (Tests.all (R := fun x a => ¬ R x a) h k.not).not

private theorem Reads.flag {f : X → Bool} (h : Reads f) : Tests (fun x => f x = true) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, polyHead hr, fun s x hx => by rw [bool_eq_of_decode (h s x hx)]; rfl⟩

private theorem Reads.off {f : X → Bool} (h : Reads f) : Tests (fun x => f x = false) := by
  simpa using h.flag.not

variable {m n : X → ℕ}

private theorem Reads.eq (h : Reads m) (k : Reads n) : Tests (fun x => m x = n x) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨_, polyNatEq hr hv, fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (h s x hx), Option.some.inj (k s x hx)]⟩

private theorem Reads.lt (h : Reads m) (k : Reads n) : Tests (fun x => m x < n x) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨_, polyNatLt hr hv, fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (h s x hx), Option.some.inj (k s x hx)]⟩

private theorem Reads.next (h : Reads m) (k : Reads n) : Tests (fun x => m x + 1 = n x) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  refine ⟨_, polyNatAdd hr (polyConst [true]) hv, fun s x hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h s x hx), Option.some.inj (k s x hx)]
  rfl

private theorem Reads.bound {l : X → List A} (h : Reads m) (k : Reads l) :
    Tests (fun x => m x < (l x).length) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨_, polyFrameLt hr hv, fun s x hx => by
    rw [frameLt_decode (k s x hx), decide_eq_true_eq, Option.some.inj (h s x hx)]⟩

private theorem Reads.count {l : X → List A} (h : Reads l) (k : Reads m) :
    Tests (fun x => (l x).length = m x) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨_, polyFrameCountEq hv hr, fun s x hx => by
    rw [frameCountEq_decode (h s x hx), decide_eq_true_eq, Option.some.inj (k s x hx)]⟩

end

/-! ### The bounded verifier -/

private abbrev Point := ℕ × ℕ
private abbrev Certificate := List ℕ × List Point × List (List Point)

private def Near (p q : Point) : Prop :=
  (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 ∨
  (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1

private def value (i : KurottoInstance) (p : Point) :=
  (i.getD p.1 []).getD p.2 (false, false, 0)

private def FromList (p : Point) (t : List Point) (q : Point) : Prop :=
  Near p q ∨ ∃ a ∈ t, Near a q

private def Discoveries (l : List ℕ) (b : List Point) (p : Point) (t : List Point) : Prop :=
  (∀ q ∈ b, FromList p t q → q ∈ t) ∧
  ∀ j ∈ l, j < t.length →
    t.getD j (0, 0) ∈ b ∧
    (∀ k ∈ l, k < t.length → t.getD j (0, 0) = t.getD k (0, 0) → j = k) ∧
    (Near p (t.getD j (0, 0)) ∨
      ∃ k ∈ l, k < j ∧ Near (t.getD k (0, 0)) (t.getD j (0, 0)))

private def Check (i : KurottoInstance) (l : List ℕ) (b : List Point) (ts : List (List Point)) :
    Prop :=
  (∀ j ∈ l, j = 0 ∨ ∃ k ∈ l, k + 1 = j) ∧
  ∃ h ∈ l, ∃ w ∈ l, 0 < h ∧ 0 < w ∧ i.length = h ∧
    (∀ r ∈ i, r.length = w ∧ ∀ e ∈ r,
      (e.2.1 = true → e.1 = true) ∧ (e.2.1 = false → e.2.2 = 0)) ∧
    (∀ q ∈ b, q.1 < h ∧ q.2 < w ∧ (value i q).1 = false) ∧
    ∀ a ∈ l, ∀ c ∈ l, a < h → c < w → (value i (a, c)).1 = true →
      (value i (a, c)).2.1 = true →
      ∃ t ∈ ts, t.length = (value i (a, c)).2.2 ∧
        (∃ n ∈ l, t.length = n) ∧ Discoveries l b (a, c) t

section

variable {X : Type} [BitstringEncoding X] {p q : X → Point}

private theorem Reads.same (hp : Reads p) (hq : Reads q) : Tests (fun x => p x = q x) := by
  simp only [Prod.ext_iff]
  exact (hp.fst.eq hq.fst).and (hp.snd.eq hq.snd)

private theorem Reads.member {t : X → List Point} (hp : Reads p) (ht : Reads t) :
    Tests (fun x => p x ∈ t x) := by
  simpa using Tests.any (R := fun x a => p x = a) ht (hp.outer.same Reads.root.snd)

private theorem Reads.near (hp : Reads p) (hq : Reads q) : Tests (fun x => Near (p x) (q x)) :=
  (((hp.fst.next hq.fst).or (hq.fst.next hp.fst)).and (hp.snd.eq hq.snd)).or
    (((hp.snd.next hq.snd).or (hq.snd.next hp.snd)).and (hp.fst.eq hq.fst))

private theorem Reads.valueAt {i : X → KurottoInstance} (hi : Reads i) (hp : Reads p) :
    Reads (fun x => value (i x) (p x)) :=
  (hi.get hp.fst []).get hp.snd (false, false, 0)

private theorem testDiscoveries {l : X → List ℕ} {b t : X → List Point}
    (hl : Reads l) (hb : Reads b) (hp : Reads p) (ht : Reads t) :
    Tests (fun x => Discoveries (l x) (b x) (p x) (t x)) := by
  unfold Discoveries FromList
  apply Tests.and
  · apply Tests.all hb
    apply Tests.imp _ (Reads.root.snd.member ht.outer)
    apply Tests.or (hp.outer.near Reads.root.snd)
    apply Tests.any ht.outer
    exact Reads.root.snd.near Reads.root.fst.snd
  · apply Tests.all hl
    apply Tests.imp (Reads.root.snd.bound ht.outer)
    have hj := (ht.outer (B := ℕ)).get Reads.root.snd (0, 0)
    apply Tests.and (hj.member hb.outer)
    apply Tests.and
    · apply Tests.all hl.outer
      apply Tests.imp (Reads.root.snd.bound ht.outer.outer)
      apply Tests.imp _ (Reads.root.fst.snd.eq Reads.root.snd)
      exact hj.outer.same (ht.outer.outer.get Reads.root.snd (0, 0))
    · apply Tests.or (hp.outer.near hj)
      apply Tests.any hl.outer
      apply Tests.and (Reads.root.snd.lt Reads.root.fst.snd)
      exact (ht.outer.outer.get Reads.root.snd (0, 0)).near hj.outer

private theorem testCheck : Tests (fun x : KurottoInstance × Certificate =>
    Check x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold Check
  have hx := Reads.root (X := KurottoInstance × Certificate)
  have hl := hx.snd.fst
  apply Tests.and
  · apply Tests.all hl
    apply Tests.or (Reads.root.snd.eq (Reads.const 0))
    apply Tests.any hl.outer
    exact Reads.root.snd.next Reads.root.fst.snd
  apply Tests.any hl
  apply Tests.any hl.outer
  have hi := hx.fst.outer (B := ℕ) |>.outer (B := ℕ)
  apply Tests.and ((Reads.const 0).lt Reads.root.fst.snd)
  apply Tests.and ((Reads.const 0).lt Reads.root.snd)
  apply Tests.and (hi.count Reads.root.fst.snd)
  apply Tests.and
  · apply Tests.all hi
    apply Tests.and (Reads.root.snd.count Reads.root.fst.snd)
    apply Tests.all Reads.root.snd
    apply Tests.and (Reads.root.snd.snd.fst.flag.imp Reads.root.snd.fst.flag)
    exact Reads.root.snd.snd.fst.off.imp (Reads.root.snd.snd.snd.eq (Reads.const 0))
  apply Tests.and
  · apply Tests.all hx.snd.snd.fst.outer.outer
    apply Tests.and (Reads.root.snd.fst.lt Reads.root.fst.fst.snd)
    apply Tests.and (Reads.root.snd.snd.lt Reads.root.fst.snd)
    exact (hi.outer.valueAt Reads.root.snd).fst.off
  apply Tests.all hl.outer.outer
  apply Tests.all hl.outer.outer.outer
  apply Tests.imp (Reads.root.fst.snd.lt Reads.root.fst.fst.fst.snd)
  apply Tests.imp (Reads.root.snd.lt Reads.root.fst.fst.snd)
  have he := ((hi.outer (B := ℕ)).outer (B := ℕ)).valueAt
    (Reads.root.fst.snd.pair Reads.root.snd)
  apply Tests.imp he.fst.flag
  apply Tests.imp he.snd.fst.flag
  apply Tests.any hx.snd.snd.snd.outer.outer.outer.outer
  apply Tests.and (Reads.root.snd.count he.outer.snd.snd)
  apply Tests.and
  · apply Tests.any hl.outer.outer.outer.outer.outer
    exact Reads.root.fst.snd.count Reads.root.snd
  exact testDiscoveries hl.outer.outer.outer.outer.outer
    hx.snd.snd.fst.outer.outer.outer.outer.outer
    (Reads.root.fst.fst.snd.pair Reads.root.fst.snd) Reads.root.snd

end

/-! ### Discovery orders and reachability -/

private def OrderOK (b : List Point) (p : Point) (t : List Point) : Prop :=
  t.Nodup ∧ t ⊆ b ∧ ∀ j < t.length,
    Near p (t.getD j (0, 0)) ∨ ∃ k < j, Near (t.getD k (0, 0)) (t.getD j (0, 0))

private theorem discoveries_iff {l : List ℕ} {b t : List Point} {p : Point}
    (hl : ∀ j < t.length, j ∈ l) : Discoveries l b p t ↔
      (∀ q ∈ b, FromList p t q → q ∈ t) ∧ OrderOK b p t := by
  refine and_congr_right fun _ => ⟨fun d => ⟨?_, ?_, ?_⟩, ?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro j k he
    apply Fin.ext
    apply (d j (hl j j.isLt) j.isLt).2.1 k (hl k k.isLt) k.isLt
    rwa [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    simpa only [List.getD_eq_getElem _ _ hj] using (d j (hl j hj) hj).1
  · intro j hj
    exact (d j (hl j hj) hj).2.2.imp_right fun ⟨k, _, hk⟩ => ⟨k, hk⟩
  · rintro ⟨hn, hb, hs⟩ j _ hj
    refine ⟨hb ?_, ?_, (hs j hj).imp_right fun ⟨k, hk, h⟩ => ⟨k, hl k (hk.trans hj), hk, h⟩⟩
    · rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    · intro k _ hk he
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at he
      exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hn
        (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) he)

private theorem OrderOK.extend {b t : List Point} {p q : Point} (ht : OrderOK b p t)
    (hb : q ∈ b) (hf : FromList p t q) (hn : q ∉ t) : OrderOK b p (t ++ [q]) := by
  refine ⟨List.nodup_append.mpr ⟨ht.1, by simp, ?_⟩, ?_, ?_⟩
  · rintro a ha c hc rfl
    exact hn ((List.mem_singleton.mp hc) ▸ ha)
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ht.2.1 h
    · rwa [List.mem_singleton.mp h]
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases h : j < t.length
  · rw [List.getD_append _ _ _ _ h]
    refine (ht.2.2 j h).imp_right fun ⟨k, hk, ha⟩ => ⟨k, hk, ?_⟩
    rwa [List.getD_append _ _ _ _ (hk.trans h)]
  have he : j = t.length := by omega
  subst j
  have hlast : (t ++ [q]).getD t.length (0, 0) = q := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
    simp
  rw [hlast]
  refine hf.imp_right fun ⟨a, ha, hadj⟩ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨k, hk, by rwa [List.getD_append _ _ _ _ hk, List.getD_eq_getElem _ _ hk]⟩

-- A longest discovery order is closed: otherwise one more black cell can be appended.
private theorem exists_order (b : List Point) (p : Point) :
    ∃ t, (∀ q ∈ b, FromList p t q → q ∈ t) ∧ OrderOK b p t := by
  let s := {t | OrderOK b p t}
  have fin : (List.length '' s).Finite := by
    apply (Set.finite_Iic b.toFinset.card).subset
    rintro _ ⟨t, ht, rfl⟩
    change OrderOK b p t at ht
    change t.length ≤ _
    rw [← List.toFinset_card_of_nodup ht.1]
    exact Finset.card_le_card fun _ ha => List.mem_toFinset.mpr (ht.2.1 (List.mem_toFinset.mp ha))
  have hnil : [] ∈ s := by simp [s, OrderOK]
  obtain ⟨t, ht, hm⟩ := Set.Finite.exists_maximalFor' List.length s fin ⟨[], hnil⟩
  change OrderOK b p t at ht
  refine ⟨t, ?_, ht⟩
  intro q hb hf
  by_contra hn
  have := hm (ht.extend hb hf hn) (by simp)
  simp at this

private def coord {i : KurottoInstance} (p : Cell i) : Point := (p.1.val, p.2.val)

private theorem coord_inj {i : KurottoInstance} : Function.Injective (coord (i := i)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem near_coord {i : KurottoInstance} {p q : Cell i} :
    Near (coord p) (coord q) ↔ (grid (rows i) (cols i)).Adj p q := by
  simp only [Near, coord, grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem order_length {i : KurottoInstance} {B : Set (Cell i)} {b t : List Point}
    (hb : ∀ q, q ∈ b ↔ q ∈ coord '' B) (p : Cell i)
    (hc : ∀ q ∈ b, FromList (coord p) t q → q ∈ t) (ht : OrderOK b (coord p) t) :
    (extending i B p).ncard = t.length := by
  have forward : ∀ j < t.length, t.getD j (0, 0) ∈ coord '' extending i B p := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hjt : t.getD j (0, 0) ∈ t := by
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem _
      obtain ⟨q, hq, eq⟩ := (hb _).mp (ht.2.1 hjt)
      refine ⟨q, ⟨hq, ?_⟩, eq⟩
      rcases ht.2.2 j hj with h | ⟨k, hk, h⟩
      · rw [← eq] at h
        exact ⟨q, near_coord.mp h, hq, SimpleGraph.Reachable.rfl⟩
      · obtain ⟨a, ⟨ha, r, hr, hrB, hreach⟩, ea⟩ := ih k hk (hk.trans hj)
        rw [← eq, ← ea] at h
        have hadj : ((grid (rows i) (cols i)).induce B).Adj ⟨a, ha⟩ ⟨q, hq⟩ := near_coord.mp h
        exact ⟨r, hr, hrB, hreach.trans hadj.reachable⟩
  have he : coord '' extending i B p = (t.toFinset : Set Point) := by
    ext q
    rw [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨v, ⟨hv, r, hr, hrB, hreach⟩, rfl⟩
      have aux : ∀ a : B, ((grid (rows i) (cols i)).induce B).Reachable ⟨r, hrB⟩ a →
          coord a.val ∈ t := by
        intro a ha
        rw [SimpleGraph.reachable_iff_reflTransGen] at ha
        induction ha with
        | refl => exact hc _ ((hb _).mpr ⟨r, hrB, rfl⟩) (.inl (near_coord.mpr hr))
        | @tail u w _ hadj ih =>
          exact hc _ ((hb _).mpr ⟨w.val, w.property, rfl⟩)
            (.inr ⟨coord u.val, ih, near_coord.mpr hadj⟩)
      exact aux ⟨v, hv⟩ hreach
    · intro hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      simpa only [List.getD_eq_getElem _ _ hj] using forward j hj
  rw [← Set.ncard_image_of_injective _ coord_inj, he, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ht.1]

/-! ### Soundness and short certificates -/

private theorem check_sound {i : KurottoInstance} {l : List ℕ} {b : List Point}
    {ts : List (List Point)} (hc : Check i l b ts) : WellFormed i ∧ KurottoFeasible i := by
  obtain ⟨hpred, h, hh, w, hw, hpos, wpos, hlen, hr, hb, hn⟩ := hc
  have cover : ∀ n ∈ l, ∀ j < n, j ∈ l := by
    intro n hn j hj
    induction n with
    | zero => omega
    | succ n ih =>
      obtain h | ⟨k, hk, he⟩ := hpred _ hn
      · omega
      have : k = n := by omega
      subst k
      exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim (fun e => e.symm ▸ hk) (ih hk)
  have hcols : cols i = w := by
    cases i with
    | nil => simp at hlen; omega
    | cons r rs => exact (hr r List.mem_cons_self).1
  have wf : WellFormed i := by
    refine ⟨by rwa [rows, hlen], hcols.symm ▸ wpos, fun r h => ?_, fun r h => (hr r h).2⟩
    exact (hr r h).1.trans hcols.symm
  let B := {q : Cell i | coord q ∈ b}
  have hb' : ∀ q, q ∈ b ↔ q ∈ coord '' B := by
    intro q
    constructor
    · intro hq
      obtain ⟨ha, hc, _⟩ := hb q hq
      exact ⟨(⟨q.1, by simpa only [rows, hlen] using ha⟩, ⟨q.2, by rwa [hcols]⟩), hq, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  refine ⟨wf, B, fun p hp => (hb _ hp).2.2, ?_⟩
  intro p h₁ h₂
  have ha : p.1.val < h := hlen ▸ p.1.isLt
  have hd : p.2.val < w := hcols ▸ p.2.isLt
  obtain ⟨t, _, ht, ⟨n, hn', rfl⟩, hd'⟩ :=
    hn _ (cover h hh _ ha) _ (cover w hw _ hd) ha hd h₁ h₂
  obtain ⟨hclosed, ho⟩ := (discoveries_iff (cover _ hn')).mp hd'
  exact (order_length hb' p hclosed ho).trans ht

private abbrev area (i : KurottoInstance) := rows i * cols i

private theorem area_le {i : KurottoInstance} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) : area i ≤ x.length := by
  have he : i.map List.length = i.map (fun _ => cols i) := List.map_congr_left hw.2.2.1
  have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
  rwa [he, List.map_const', List.sum_replicate_nat] at h

private theorem card_cells (i : KurottoInstance) : Nat.card (Cell i) = area i := by
  simp [Nat.card_eq_fintype_card, Cell, area]

private theorem short_certificate {i : KurottoInstance} (hw : WellFormed i)
    (hf : KurottoFeasible i) :
    ∃ b ts, Check i (List.range (area i + 1)) b ts ∧ b.length ≤ area i ∧
      (∀ q ∈ b, q.1 < rows i ∧ q.2 < cols i) ∧ ts.length ≤ area i ∧
      ∀ t ∈ ts, t.length ≤ area i ∧ t ⊆ b := by
  classical
  obtain ⟨B, hs, hn⟩ := hf
  let b := (B.toFinset.toList.map coord)
  have hb : ∀ q, q ∈ b ↔ q ∈ coord '' B := by simp [b, Set.mem_image]
  choose order ho using fun p : Cell i => exists_order b (coord p)
  have hlen (p : Cell i) : (order p).length = (extending i B p).ncard :=
    (order_length hb p (ho p).1 (ho p).2).symm
  have hbound (p : Cell i) : (order p).length ≤ area i := by
    rw [hlen, ← card_cells]
    exact Set.ncard_le_card _
  let ts := (Finset.univ : Finset (Cell i)).toList.map order
  have hrow : rows i ≤ area i := Nat.le_mul_of_pos_right _ hw.2.1
  have hcol : cols i ≤ area i := Nat.le_mul_of_pos_left _ hw.1
  have hin {j : ℕ} (h : j ≤ area i) : j ∈ List.range (area i + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le h)
  refine ⟨b, ts, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, rows i, hin hrow, cols i, hin hcol, hw.1, hw.2.1, rfl,
      fun r hr => ⟨hw.2.2.1 r hr, hw.2.2.2 r hr⟩, ?_, ?_⟩
    · rintro (_ | j) hj
      · exact .inl rfl
      · exact .inr ⟨j, hin (by have := List.mem_range.mp hj; omega), rfl⟩
    · intro q hq
      obtain ⟨v, hv, rfl⟩ := (hb q).mp hq
      exact ⟨v.1.isLt, v.2.isLt, hs v hv⟩
    · intro a _ c _ ha hc h₁ h₂
      let p : Cell i := (⟨a, ha⟩, ⟨c, hc⟩)
      refine ⟨order p, List.mem_map.mpr ⟨p, by simp, rfl⟩, (hlen p).trans (hn p h₁ h₂),
        ⟨_, hin (hbound p), rfl⟩, ?_⟩
      exact (discoveries_iff (fun j hj => hin (hj.le.trans (hbound p)))).mpr (ho p)
  · rw [← card_cells]
    simpa only [b, List.length_map, Finset.length_toList, ← Set.ncard_eq_toFinset_card'] using
      Set.ncard_le_card B
  · intro q hq
    obtain ⟨v, _, rfl⟩ := (hb q).mp hq
    exact ⟨v.1.isLt, v.2.isLt⟩
  · simp [ts, Cell, area]
  · intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    exact ⟨hbound p, (ho p).2.2.1⟩

private theorem encoded_bound {i : KurottoInstance} {b : List Point} {ts : List (List Point)}
    {n : ℕ} (hw : WellFormed i) (ha : area i ≤ n) (hb : b.length ≤ area i)
    (hp : ∀ q ∈ b, q.1 < rows i ∧ q.2 < cols i) (ht : ts.length ≤ area i)
    (hs : ∀ t ∈ ts, t.length ≤ area i ∧ t ⊆ b) :
    (bitEncode (List.range (area i + 1), b, ts)).length ≤ 50 * (n + 1) ^ 3 := by
  have hrow : rows i ≤ area i := Nat.le_mul_of_pos_right _ hw.2.1
  have hcol : cols i ≤ area i := Nat.le_mul_of_pos_left _ hw.1
  have size {k : ℕ} (h : k ≤ n) : k.size ≤ n := Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)
  have hpt (q : Point) (hq : q ∈ b) : (bitEncode q).length ≤ 3 * n + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := size ((hp q hq).1.le.trans (hrow.trans ha))
    have := size ((hp q hq).2.le.trans (hcol.trans ha))
    omega
  have hlist (t : List Point) (hl : t.length ≤ area i) (hsub : t ⊆ b) :
      (bitEncode t).length ≤ n * (2 * (3 * n + 1) + 1) :=
    (length_encode_list_le _ t fun q hq => hpt q (hsub hq)).trans
      (Nat.mul_le_mul_right _ (hl.trans ha))
  have hts := (length_encode_list_le _ ts fun t h => hlist t (hs t h).1 (hs t h).2).trans
    (Nat.mul_le_mul_right _ (ht.trans ha))
  have hbs := hlist b hb (fun _ h => h)
  have hidx : (bitEncode (List.range (area i + 1))).length ≤ (n + 1) * (2 * n + 1) := by
    refine (length_encode_list_le n _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro k hk
      rw [BinaryNatEncoding.length_bitEncode]
      exact size ((Nat.le_of_lt_succ (List.mem_range.mp hk)).trans ha)
    · simpa using ha
  change (delimit (bitEncode (List.range (area i + 1))) ++
    (delimit (bitEncode b) ++ bitEncode ts)).length ≤ _
  simp only [List.length_append, length_delimit]
  ring_nf at hidx hts hbs ⊢
  omega

/-! ### The bitstring verifier -/

private def verify (test : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := KurottoInstance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    test (delimit q.1 ++ q.2)

private theorem polyVerify {test : Bits → Bool} (ht : IsPolyTime test) :
    IsPolyTime (verify test) := by
  have hentry := polyDecodable_prod polyDecodable_bool
    (polyDecodable_prod polyDecodable_bool polyDecodable_nat)
  have hi : PolyDecodable KurottoInstance := polyDecodable_list (polyDecodable_list hentry)
  have hp : PolyDecodable (List Point) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod hp (polyDecodable_list hp))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have left := polyFirstFrame.comp hu
  have right := polyAfterFrame.comp hu
  refine polyFromRaw (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (hi _ left) (hc _ right)) ((polyPack left right).comp ht)) ?_
  rintro ⟨x, y⟩
  have hxy : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [verify, hxy, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-- **KUROTTO belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem kurotto_mem_NP : kurottoDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨test, ht, hcheck⟩ := testCheck
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 3, verify test, polyVerify ht, fun x => ?_⟩
  cases hx : bitDecode (α := KurottoInstance) x with
  | none => simp [kurottoDec, verify, hx]
  | some i =>
    simp only [kurottoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨b, ts, hc, hb, hp, hl, hs⟩ := short_certificate hw hf
      let c : Certificate := (List.range (area i + 1), b, ts)
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa [c] using encoded_bound hw (area_le hx hw) hb hp hl hs
      · simpa only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] using
          (hcheck _ _ (packed hx (bitDecode_bitEncode c))).mpr hc
    · rintro ⟨y, _, hy⟩
      cases hy' : bitDecode (α := Certificate) y with
      | none => simp [verify, hy'] at hy
      | some c =>
        simp only [verify, hx, hy', Option.isSome_some, Bool.true_and] at hy
        exact check_sound ((hcheck _ _ (packed hx hy')).mp hy)

end MetaMathlibExt.Complexity.NPComplete.Kurotto
