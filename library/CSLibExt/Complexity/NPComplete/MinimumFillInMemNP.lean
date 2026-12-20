/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumFillInDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MINIMUM FILL-IN belongs to NP

The binary vertex count can be exponentially larger than the input. We keep only fill edges
between original endpoints and supply ranks only for those endpoints. We test the clique rule
also for tied ranks, so any refinement of the chosen ranks gives an elimination order. Neither
sorting all vertices nor enumerating isolated vertices is part of the verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Rows := List (ℕ × ℕ)
private abbrev Cert := Rows × Rows
private abbrev Bits := List Bool

/-! ### Tests on possibly noncanonical payloads

`Field` produces some representation of a projected value. `Test` must answer correctly on
*every* representation of its argument. The outer verifier separately checks decodability.
-/

section Tests

variable {D α β : Type} [BitstringEncoding D] [BitstringEncoding α] [BitstringEncoding β]

private def Field (p : D → α) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ s d, bitDecode s = some d → bitDecode (f s) = some (p d)

private def Test (p : D → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ s d, bitDecode s = some d → (f s = true ↔ p d)

private theorem root : Field (fun d : D => d) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Field.left {p : D → α × β} (hp : Field p) : Field (fun d => (p d).1) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, hf.comp polyFirstFrame, fun s d hd => (decode_pair_fields (h s d hd)).1⟩

private theorem Field.right {p : D → α × β} (hp : Field p) : Field (fun d => (p d).2) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, hf.comp polyAfterFrame, fun s d hd => (decode_pair_fields (h s d hd)).2⟩

private theorem Field.lift {p : D → α} (hp : Field p) : Field (fun d : D × β => p d.1) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ hd => h _ _ (decode_pair_fields hd).1⟩

variable {P Q : D → Prop}

private theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun d => P d ∧ Q d) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun s d hd => by simp [h s d hd, k s d hd]⟩

private theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun d => P d ∨ Q d) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, combine Bool.or hf hg, fun s d hd => by simp [h s d hd, k s d hd]⟩

private theorem Test.neg (hp : Test P) : Test (fun d => ¬ P d) := by
  obtain ⟨_, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun s d hd => by simp [← h s d hd]⟩

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun d => P d → Q d) := by
  simpa only [imp_iff_not_or] using hp.neg.or hq

private theorem Field.lt {p q : D → ℕ} (hp : Field p) (hq : Field q) :
    Test (fun d => p d < q d) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, polyNatLt hf hg, fun s d hd => by
    rw [decide_eq_true_eq, Option.some.inj (h s d hd), Option.some.inj (k s d hd)]⟩

private theorem Field.eq {p q : D → ℕ} (hp : Field p) (hq : Field q) :
    Test (fun d => p d = q d) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, polyNatEq hf hg, fun s d hd => by
    rw [decide_eq_true_eq, Option.some.inj (h s d hd), Option.some.inj (k s d hd)]⟩

private theorem Field.budget {l : D → Rows} {n : D → ℕ} (hl : Field l) (hn : Field n) :
    Test (fun d => (l d).length ≤ n d) := by
  obtain ⟨_, hf, h⟩ := hl
  obtain ⟨_, hg, k⟩ := hn
  refine ⟨_, polyNotB (polyFrameLt hg hf), fun s d hd => ?_⟩
  rw [frameLt_decode (h s d hd), Option.some.inj (k s d hd)]
  simp

private theorem Field.all {l : D → List α} {R : D → α → Prop} (hl : Field l)
    (hr : Test (fun z : D × α => R z.1 z.2)) : Test (fun d => ∀ a ∈ l d, R d a) := by
  classical
  obtain ⟨_, hf, h⟩ := hl
  obtain ⟨g, hg, k⟩ := hr
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun x y => g (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) hi hf, fun s d hd => ?_⟩
  rw [allF_decode (Q := fun a => decide (R d a)) (h s d hd) ?_]
  · simp
  · intro b a ha
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact k _ (d, a) (by simp [bitDecode_prod_eq, hd, ha])

private theorem Field.someRow {l : D → Rows} {R : D → ℕ × ℕ → Prop} (hl : Field l)
    (hr : Test (fun z : D × (ℕ × ℕ) => R z.1 z.2)) :
    Test (fun d => ∃ a ∈ l d, R d a) := by
  simpa using (hl.all (R := fun d a => ¬ R d a) hr.neg).neg

private theorem Field.edge {l : D → Rows} {u v : D → ℕ} (hl : Field l) (hu : Field u)
    (hv : Field v) : Test (fun d => (u d, v d) ∈ l d) := by
  have h := hl.someRow (R := fun d a => a.1 = u d ∧ a.2 = v d)
    ((root.right.left.eq hu.lift).and (root.right.right.eq hv.lift))
  simpa only [← Prod.mk.injEq, Prod.mk.eta, exists_eq_right] using h

-- A nonempty framed list is also a pair of its head and tail. Drop the head unless it occurs
-- again, in which case freeze on this nonempty suffix. Equality here is of decoded pairs.
private theorem testNodup : Test (fun l : Rows => l.Nodup) := by
  have hm : Test (fun z : (ℕ × ℕ) × Rows => z.1 ∈ z.2) :=
    root.right.edge root.left.left root.left.right
  obtain ⟨dup, hp, hs⟩ := hm
  let step (s : Bits) := if dup s then s else afterFrame s
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hstep : IsPolyTime step := polyIte hp hi polyAfterFrame
  have loop := IsPolyTime.iterate hstep 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s
    unfold step
    split <;> omega)
  refine ⟨_, loop.comp polyIsEmpty, fun s l hl => ?_⟩
  suffices ∀ n, l.length ≤ n → ((step^[n] s).isEmpty = true ↔ l.Nodup) by
    exact this ((bitEncode s).length + 1) (by
      rw [length_bitEncode_bits]
      have := decoded_list_length_le hl
      omega)
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some l at hl
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
  rw [blocks_decode_sound hb]
  have rel := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb hl hm
  induction rel with
  | nil =>
    have h0 : step [] = [] := by simp [step]
    intro n _
    simp [Function.iterate_fixed h0]
  | @cons b a bs as ha ht ih =>
    let t := (bs.map delimit).flatten
    have hd : bitDecode t = some as := by
      change (undelimitBlocks t).bind (List.mapM bitDecode) = some as
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      exact List.mapM_eq_some_iff_forall₂.mpr ht
    have he := hs (delimit b ++ t) (a, as) (by
      rw [bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
      simp only [ha, hd, Option.bind_some, Option.map_some])
    change dup (delimit b ++ t) = true ↔ a ∈ as at he
    intro n hn
    change (step^[n] (delimit b ++ t)).isEmpty = true ↔ (a :: as).Nodup
    by_cases h : a ∈ as
    · have fix : step (delimit b ++ t) = delimit b ++ t := by simp [step, he, h]
      rw [Function.iterate_fixed fix]
      cases b <;> simp [delimit, h]
    · cases n with
      | zero => simp at hn
      | succ n =>
        have drop : step (delimit b ++ t) = t := by simp [step, he, h]
        rw [Function.iterate_succ_apply, drop, List.nodup_cons, and_iff_right h]
        exact ih n (Nat.le_of_succ_le_succ hn)

private theorem Field.nodup {l : D → Rows} (hl : Field l) : Test (fun d => (l d).Nodup) := by
  obtain ⟨_, hf, h⟩ := hl
  obtain ⟨_, hg, k⟩ := testNodup
  exact ⟨_, hf.comp hg, fun s d hd => k _ _ (h s d hd)⟩

end Tests

/-! ### Certificate predicate and verifier -/

private def linked (E A : Rows) (x y : ℕ) : Prop :=
  x ≠ y ∧ (((x, y) ∈ E ∨ (x, y) ∈ A) ∨ ((y, x) ∈ E ∨ (y, x) ∈ A))

private def covered (R E : Rows) : Prop :=
  ∀ e ∈ E, (∃ t ∈ R, t.1 = e.1) ∧ (∃ t ∈ R, t.1 = e.2)

private def clique (E A R : Rows) : Prop :=
  ∀ v ∈ R, ∀ a ∈ R, ∀ b ∈ R, a.1 ≠ b.1 → ¬ a.2 < v.2 → ¬ b.2 < v.2 →
    linked E A v.1 a.1 → linked E A v.1 b.1 → linked E A a.1 b.1

private def valid (i : MinimumFillInInstance) (c : Cert) : Prop :=
  WellFormed i ∧ WellFormed (i.1, c.1, i.2.2) ∧ c.1.length ≤ i.2.2 ∧
    (∀ e ∈ c.1, (e.2, e.1) ∉ i.2.1 ∧ e ∉ i.2.1) ∧
    covered c.2 i.2.1 ∧ covered c.2 c.1 ∧ clique i.2.1 c.1 c.2

section

variable {D : Type} [BitstringEncoding D] {E A R : D → Rows} {n k x y : D → ℕ}

private theorem testLinked (e : Field E) (a : Field A) (u : Field x) (v : Field y) :
    Test (fun d => linked (E d) (A d) (x d) (y d)) :=
  (u.eq v).neg.and (((e.edge u v).or (a.edge u v)).or ((e.edge v u).or (a.edge v u)))

private theorem testCovered (r : Field R) (e : Field E) : Test (fun d => covered (R d) (E d)) := by
  unfold covered
  apply e.all
  apply Test.and
  · apply r.lift.someRow
    exact root.right.left.eq root.left.right.left
  · apply r.lift.someRow
    exact root.right.left.eq root.left.right.right

private theorem testEdges (u : Field n) (e : Field E) :
    Test (fun d => WellFormed (n d, E d, k d)) := by
  apply Test.and e.nodup
  apply e.all
  have z := (root (D := D × (ℕ × ℕ))).right
  exact (z.left.lt u.lift).and ((z.right.lt u.lift).and
    ((z.left.eq z.right).neg.and (e.lift.edge z.right z.left).neg))

private theorem testClique (e : Field E) (a : Field A) (r : Field R) :
    Test (fun d => clique (E d) (A d) (R d)) := by
  unfold clique
  apply r.all
  apply r.lift.all
  apply r.lift.lift.all
  have z := root (D := ((D × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ))
  have v := z.left.left.right
  have i := z.left.right
  have j := z.right
  apply Test.imp (i.left.eq j.left).neg
  apply Test.imp (i.right.lt v.right).neg
  apply Test.imp (j.right.lt v.right).neg
  apply Test.imp (testLinked e.lift.lift.lift a.lift.lift.lift v.left i.left)
  apply Test.imp (testLinked e.lift.lift.lift a.lift.lift.lift v.left j.left)
  exact testLinked e.lift.lift.lift a.lift.lift.lift i.left j.left

end

private theorem testValid : Test (fun z : MinimumFillInInstance × Cert => valid z.1 z.2) := by
  have z := root (D := MinimumFillInInstance × Cert)
  have n := z.left.left
  have e := z.left.right.left
  have k := z.left.right.right
  have a := z.right.left
  have r := z.right.right
  unfold valid
  apply Test.and (testEdges (k := fun d => d.1.2.2) n e)
  apply Test.and (testEdges (k := fun d => d.1.2.2) n a)
  apply Test.and (a.budget k)
  refine Test.and (a.all ?_) ((testCovered r e).and ((testCovered r a).and (testClique e a r)))
  have t := (root (D := (MinimumFillInInstance × Cert) × (ℕ × ℕ))).right
  exact (e.lift.edge t.right t.left).neg.and (e.lift.edge t.left t.right).neg

private theorem verifier : ∃ f : Bits × Bits → Bool, IsPolyTime f ∧ ∀ x w,
    f (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  obtain ⟨g, hg, hs⟩ := testValid
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have dec := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod rows polyDecodable_nat)) (polyDecodable_prod rows rows)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have raw := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  let f (q : Bits × Bits) := (bitDecode (α := MinimumFillInInstance × Cert)
    (delimit q.1 ++ q.2)).isSome && g (delimit q.1 ++ q.2)
  refine ⟨f, Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (dec _ raw) (raw.comp hg)) ?_, fun x w => ?_⟩
  · rintro ⟨x, w⟩
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, f]
  · have split := bitDecode_prod_eq (α := MinimumFillInInstance) (β := Cert) (delimit x ++ w)
    rw [undelimit_delimit, Option.bind_some] at split
    cases hx : bitDecode (α := MinimumFillInInstance) x with
    | none => simp [f, split, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [f, split, hx, hw]
      | some c =>
        have h := hs (delimit x ++ w) (i, c) (by simp [split, hx, hw])
        simp [f, split, hx, hw, h]

/-! ### From a certificate to a full ordering -/

private theorem adj_iff {i : MinimumFillInInstance} {A : Rows} {a b : Fin i.1} :
    (GraphAug i A).Adj a b ↔ linked i.2.1 A a b := by
  simp only [GraphAug, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, linked,
    List.mem_append, ne_eq, Fin.val_inj]

private theorem covered.ends {E A R : Rows} (h : covered R E) (k : covered R A)
    {u v : ℕ} (m : linked E A u v) : (∃ t ∈ R, t.1 = u) ∧ (∃ t ∈ R, t.1 = v) := by
  rcases m.2 with (m | m) | (m | m)
  · exact h _ m
  · exact k _ m
  · exact (h _ m).symm
  · exact (k _ m).symm

private theorem orderByRank {n : ℕ} (r : Fin n → ℕ) :
    ∃ l : List (Fin n), l.Perm (List.finRange n) ∧
      ∀ x y, l.idxOf x < l.idxOf y → r x ≤ r y := by
  let cmp (x y : Fin n) := decide (r x ≤ r y)
  let l := (List.finRange n).mergeSort cmp
  have perm : l.Perm (List.finRange n) := List.mergeSort_perm _ _
  have sorted : l.Pairwise (fun x y => cmp x y = true) :=
    List.pairwise_mergeSort (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp [cmp, le_total]) _
  refine ⟨l, perm, fun x y h => ?_⟩
  have bound (a : Fin n) : l.idxOf a < l.length :=
    List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr (List.mem_finRange a))
  have rel := List.pairwise_iff_getElem.mp sorted _ _ (bound x) (bound y) h
  simpa only [cmp, decide_eq_true_eq, List.getElem_idxOf] using rel

private theorem sound {i : MinimumFillInInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ MinimumFillInFeasible i := by
  classical
  obtain ⟨hw, ha, hk, hd, he, hc, rule⟩ := h
  let seen (x : ℕ) := ∃ t ∈ c.2, t.1 = x
  let r (x : ℕ) := if s : seen x then (Classical.choose s).2 else 0
  have row {x : ℕ} (s : seen x) : (x, r x) ∈ c.2 := by
    obtain ⟨hm, hx⟩ := Classical.choose_spec s
    simpa only [r, dite_eq_left s, hx, Prod.mk.eta] using
      (show ((Classical.choose s).1, (Classical.choose s).2) ∈ c.2 from hm)
  obtain ⟨l, perm, mono⟩ := orderByRank (fun x : Fin i.1 => r x)
  refine ⟨hw, l, perm, c.1, ha.1, hk, fun e m => ?_, fun v a b ab va vb h₁ h₂ => ?_⟩
  · obtain ⟨u, w, ne, rev⟩ := ha.2 e m
    exact ⟨u, w, ne, rev, hd e m⟩
  · have m := adj_iff.mp h₁
    have k := adj_iff.mp h₂
    obtain ⟨sv, sa⟩ := he.ends hc m
    have sb := (he.ends hc k).2
    exact adj_iff.mpr (rule _ (row sv) _ (row sa) _ (row sb) (fun eq => ab (Fin.ext eq))
      (not_lt.mpr (mono v a va)) (not_lt.mpr (mono v b vb)) m k)

/-! ### Restricting witnesses to the input endpoints -/

private theorem complete {i : MinimumFillInInstance} (hw : WellFormed i)
    (hf : MinimumFillInFeasible i) :
    ∃ c : Cert, valid i c ∧ c.1.length ≤ (2 * i.2.1.length) ^ 2 ∧
      c.2.length ≤ 2 * i.2.1.length ∧ ∀ t ∈ c.2, t.1 < i.1 ∧ t.2 < i.1 := by
  obtain ⟨l, perm, A, nd, budget, legal, perfect⟩ := hf
  let V := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have size : V.length = 2 * i.2.1.length := by simp [V, two_mul]
  have inRange {x : ℕ} (h : x ∈ V) : x < i.1 := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.2 e he).2.1
  let B := A.filter fun e => decide (e.1 ∈ V ∧ e.2 ∈ V)
  have sub : B.Sublist A := List.filter_sublist
  have ends {e : ℕ × ℕ} (m : e ∈ B) : e.1 ∈ V ∧ e.2 ∈ V :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have keep {x y : Fin i.1} (hx : x.val ∈ V) (hy : y.val ∈ V) :
      linked i.2.1 B x y ↔ (GraphAug i A).Adj x y := by
    rw [adj_iff]
    simp [linked, B, hx, hy]
  let R := V.attach.map fun x => (x.val, l.idxOf (⟨x.val, inRange x.property⟩ : Fin i.1))
  have has {x : ℕ} (m : x ∈ V) : ∃ t ∈ R, t.1 = x :=
    ⟨_, List.mem_map_of_mem (a := (⟨x, m⟩ : {x // x ∈ V})) (by simp), rfl⟩
  have row {t : ℕ × ℕ} (m : t ∈ R) : ∃ x : Fin i.1, x.val ∈ V ∧ t = (x.val, l.idxOf x) := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp m
    exact ⟨⟨x.val, inRange x.property⟩, x.property, rfl⟩
  have mem (x : Fin i.1) : x ∈ l := perm.mem_iff.mpr (List.mem_finRange x)
  have strict {x y : Fin i.1} (ne : x.val ≠ y.val) (le : ¬ l.idxOf y < l.idxOf x) :
      l.idxOf x < l.idxOf y :=
    lt_of_le_of_ne (not_lt.mp le) fun eq => ne (congrArg Fin.val ((List.idxOf_inj (mem x)).mp eq))
  have hb := nd.sublist sub
  refine ⟨(B, R), ⟨hw, ⟨hb, ?_⟩, sub.length_le.trans budget, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e m
    obtain ⟨u, v, ne, rev, _⟩ := legal e (sub.subset m)
    exact ⟨u, v, ne, fun h => rev (sub.subset h)⟩
  · exact fun e m => (legal e (sub.subset m)).2.2.2.2
  · intro e m
    exact ⟨has (List.mem_append_left _ (List.mem_map_of_mem m)),
      has (List.mem_append_right _ (List.mem_map_of_mem m))⟩
  · exact fun _ m => ⟨has (ends m).1, has (ends m).2⟩
  · intro v mv a ma b mb
    obtain ⟨x, hx, rfl⟩ := row mv
    obtain ⟨y, hy, rfl⟩ := row ma
    obtain ⟨z, hz, rfl⟩ := row mb
    intro ne le₁ le₂ xy xz
    exact (keep hy hz).mpr (perfect x y z (fun h => ne (congrArg Fin.val h))
      (strict xy.1 le₁) (strict xz.1 le₂) ((keep hx hy).mp xy) ((keep hx hz).mp xz))
  · have hs : B ⊆ V ×ˢ V := fun _ m => List.mem_product.mpr (ends m)
    simpa only [List.length_product, size, pow_two] using hb.length_le_of_subset hs
  · simp [R, size]
  · intro t m
    obtain ⟨x, _, rfl⟩ := row m
    refine ⟨x.isLt, ?_⟩
    simpa only [perm.length_eq, List.length_finRange] using List.idxOf_lt_length_iff.mpr (mem x)

private theorem rowBits {n : ℕ} {l : Rows} (h : ∀ t ∈ l, t.1 < n ∧ t.2 < n) :
    (bitEncode l).length ≤ l.length * (6 * n.size + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length]
  refine (List.sum_le_length_nsmul _ (6 * n.size + 3) ?_).trans (by simp)
  intro b m
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp m
  have := Nat.size_le_size (h t ht).1.le
  have := Nat.size_le_size (h t ht).2.le
  omega

private theorem short {x : Bits} {i : MinimumFillInInstance} (hx : bitDecode x = some i)
    {c : Cert} (hv : valid i c) (ha : c.1.length ≤ (2 * i.2.1.length) ^ 2)
    (hr : c.2.length ≤ 2 * i.2.1.length) (ht : ∀ t ∈ c.2, t.1 < i.1 ∧ t.2 < i.1) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hn : i.1.size ≤ x.length := by
    have h : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← h, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    refine (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans ?_
    obtain ⟨p, r, rfl, _, _⟩ := decoded_pair_parts hx
    rw [firstFrame_delimit, List.length_append, length_delimit]
    omega
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have scale := Nat.mul_le_mul_left 2 hm
  have cost : 6 * i.1.size + 3 ≤ 6 * x.length + 3 := by omega
  have add := (rowBits (l := c.1) (n := i.1) fun e m =>
    ⟨(hv.2.1.2 e m).1, (hv.2.1.2 e m).2.1⟩).trans
      (Nat.mul_le_mul (ha.trans (Nat.pow_le_pow_left scale 2)) cost)
  have ranks := (rowBits ht).trans (Nat.mul_le_mul (hr.trans scale) cost)
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **MINIMUM FILL-IN (CHORDAL COMPLETION) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumFillIn_mem_NP :
    minimumFillInDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨f, poly, spec⟩ := verifier
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, f, poly, fun x => ?_⟩
  simp only [minimumFillInDec, spec]
  cases hx : bitDecode (α := MinimumFillInInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hv, ha, hr, ht⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short hx hv ha hr ht, i, c, rfl, bitDecode_bitEncode _, hv⟩
    · rintro ⟨_, _, _, c, rfl, _, hv⟩
      exact sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
