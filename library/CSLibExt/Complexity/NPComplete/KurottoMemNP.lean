/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KurottoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open DecodedInputTests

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

private theorem Checks.flag {f : X → Bool} (h : Reads f) : Checks (fun x => f x = true) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, polyHead hr, fun hx => by rw [bool_eq_of_decode (h hx)]; rfl⟩

private theorem Checks.off {f : X → Bool} (h : Reads f) : Checks (fun x => f x = false) := by
  simpa using (Checks.flag h).not

private theorem Checks.next {m n : X → ℕ} (h : Reads m) (k : Reads n) :
    Checks (fun x => m x + 1 = n x) :=
  Checks.eq (Decoded.Reads.add h (Reads.const 1)) k

private theorem Checks.same (hp : Reads p) (hq : Reads q) : Checks (fun x => p x = q x) := by
  simp only [Prod.ext_iff]
  exact (Checks.eq hp.fst hq.fst).and (Checks.eq hp.snd hq.snd)

private theorem Checks.near (hp : Reads p) (hq : Reads q) : Checks (fun x => Near (p x) (q x)) :=
  (((Checks.next hp.fst hq.fst).or (Checks.next hq.fst hp.fst)).and (Checks.eq hp.snd hq.snd)).or
    (((Checks.next hp.snd hq.snd).or (Checks.next hq.snd hp.snd)).and (Checks.eq hp.fst hq.fst))

private theorem Reads.valueAt {i : X → KurottoInstance} (hi : Reads i) (hp : Reads p) :
    Reads (fun x => value (i x) (p x)) :=
  Decoded.Reads.getD (Decoded.Reads.getD hi hp.fst []) hp.snd (false, false, 0)

private theorem testDiscoveries {l : X → List ℕ} {b t : X → List Point}
    (hl : Reads l) (hb : Reads b) (hp : Reads p) (ht : Reads t) :
    Checks (fun x => Discoveries (l x) (b x) (p x) (t x)) := by
  unfold Discoveries FromList
  apply Checks.and
  · apply Checks.all hb
    apply Checks.imp _ (Checks.edge ht.lift Reads.self.snd.fst Reads.self.snd.snd)
    apply Checks.or (Checks.near hp.lift Reads.self.snd)
    apply Checks.any ht.lift
    exact Checks.near Reads.self.snd Reads.self.fst.snd
  · apply Checks.all hl
    apply Checks.imp (Decoded.Reads.ltLen Reads.self.snd ht.lift)
    have hj : Reads (fun z : X × ℕ => (t z.1).getD z.2 (0, 0)) :=
      Decoded.Reads.getD ht.lift Reads.self.snd (0, 0)
    apply Checks.and (Checks.edge hb.lift hj.fst hj.snd)
    apply Checks.and
    · apply Checks.all hl.lift
      apply Checks.imp (Decoded.Reads.ltLen Reads.self.snd ht.lift.lift)
      apply Checks.imp _ (Checks.eq Reads.self.fst.snd Reads.self.snd)
      exact Checks.same hj.lift (Decoded.Reads.getD ht.lift.lift Reads.self.snd (0, 0))
    · apply Checks.or (Checks.near hp.lift hj)
      apply Checks.any hl.lift
      apply Checks.and (Checks.lt Reads.self.snd Reads.self.fst.snd)
      exact Checks.near (Decoded.Reads.getD ht.lift.lift Reads.self.snd (0, 0)) hj.lift

private theorem testCheck : Checks (fun x : KurottoInstance × Certificate =>
    Check x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold Check
  have hx := Reads.self (α := KurottoInstance × Certificate)
  have hl := hx.snd.fst
  apply Checks.and
  · apply Checks.all hl
    apply Checks.or (Checks.eq Reads.self.snd (Reads.const 0))
    apply Checks.any hl.lift
    exact Checks.next Reads.self.snd Reads.self.fst.snd
  apply Checks.any hl
  apply Checks.any hl.lift
  have hi := hx.fst.lift (γ := ℕ) |>.lift (γ := ℕ)
  apply Checks.and (Checks.lt (Reads.const 0) Reads.self.fst.snd)
  apply Checks.and (Checks.lt (Reads.const 0) Reads.self.snd)
  apply Checks.and (Checks.lengthEq hi Reads.self.fst.snd)
  apply Checks.and
  · apply Checks.all hi
    apply Checks.and (Checks.lengthEq Reads.self.snd Reads.self.fst.snd)
    apply Checks.all Reads.self.snd
    apply Checks.and ((Checks.flag Reads.self.snd.snd.fst).imp (Checks.flag Reads.self.snd.fst))
    exact (Checks.off Reads.self.snd.snd.fst).imp (Checks.eq Reads.self.snd.snd.snd (Reads.const 0))
  apply Checks.and
  · apply Checks.all hx.snd.snd.fst.lift.lift
    apply Checks.and (Checks.lt Reads.self.snd.fst Reads.self.fst.fst.snd)
    apply Checks.and (Checks.lt Reads.self.snd.snd Reads.self.fst.snd)
    exact Checks.off (Reads.valueAt hi.lift Reads.self.snd).fst
  apply Checks.all hl.lift.lift
  apply Checks.all hl.lift.lift.lift
  apply Checks.imp (Checks.lt Reads.self.fst.snd Reads.self.fst.fst.fst.snd)
  apply Checks.imp (Checks.lt Reads.self.snd Reads.self.fst.fst.snd)
  have he := Reads.valueAt ((hi.lift (γ := ℕ)).lift (γ := ℕ))
    (Reads.self.fst.snd.pair Reads.self.snd)
  apply Checks.imp (Checks.flag he.fst)
  apply Checks.imp (Checks.flag he.snd.fst)
  apply Checks.any hx.snd.snd.snd.lift.lift.lift.lift
  apply Checks.and (Checks.lengthEq Reads.self.snd he.lift.snd.snd)
  apply Checks.and
  · apply Checks.any hl.lift.lift.lift.lift.lift
    exact Checks.lengthEq Reads.self.fst.snd Reads.self.snd
  exact testDiscoveries hl.lift.lift.lift.lift.lift
    hx.snd.snd.fst.lift.lift.lift.lift.lift
    (Reads.self.fst.fst.snd.pair Reads.self.fst.snd) Reads.self.snd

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

private theorem area_le {i : KurottoInstance} {x : List Bool} (hx : bitDecode x = some i)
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
  have size {k : ℕ} (h : k ≤ n) : k.size ≤ n := (size_le_self k).trans h
  have hpt (q : Point) (hq : q ∈ b) : (bitEncode q).length ≤ 3 * n + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := size ((hp q hq).1.le.trans (hrow.trans ha))
    have := size ((hp q hq).2.le.trans (hcol.trans ha))
    omega
  have hlist (t : List Point) (hl : t.length ≤ area i) (hsub : t ⊆ b) :
      (bitEncode t).length ≤ n * (2 * (3 * n + 1) + 1) :=
    (length_bitEncode_list_le (l := t) fun q hq => hpt q (hsub hq)).trans
      (Nat.mul_le_mul_right _ (hl.trans ha))
  have hts := (length_bitEncode_list_le (l := ts) fun t h => hlist t (hs t h).1 (hs t h).2).trans
    (Nat.mul_le_mul_right _ (ht.trans ha))
  have hbs := hlist b hb (fun _ h => h)
  have hidx : (bitEncode (List.range (area i + 1))).length ≤ (n + 1) * (2 * n + 1) := by
    refine (list_nat_encode_length_le _ n ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact fun _ hk => size ((Nat.le_of_lt_succ (List.mem_range.mp hk)).trans ha)
    · simpa using ha
  simp only [length_bitEncode_prod]
  ring_nf at hidx hts hbs ⊢
  omega

/-! ### The bitstring verifier -/

/-- **KUROTTO belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem kurotto_mem_NP : kurottoDec ∈ Cslib.Complexity.NP := by
  classical
  have hentry := polyDecodable_prod polyDecodable_bool
    (polyDecodable_prod polyDecodable_bool polyDecodable_nat)
  have hi : PolyDecodable KurottoInstance := polyDecodable_list (polyDecodable_list hentry)
  have hp : PolyDecodable (List Point) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod hp (polyDecodable_list hp))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ KurottoFeasible i)
    (check := fun i c => Check i c.1 c.2.1 c.2.2) hi hc (Polynomial.C 50 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) testCheck (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := KurottoInstance) x <;> simp [kurottoDec, hx]
  · obtain ⟨b, ts, hcheck, hb, hp, hl, hs⟩ := short_certificate hg.1 hg.2
    refine ⟨(List.range (area i + 1), b, ts), hcheck, ?_⟩
    simpa using encoded_bound hg.1 (area_le hx hg.1) hb hp hl hs

end MetaMathlibExt.Complexity.NPComplete.Kurotto
