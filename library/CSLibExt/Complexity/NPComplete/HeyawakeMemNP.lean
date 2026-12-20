/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HeyawakeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# HEYAWAKE belongs to NP

The certificate contains a list of indices and a table. Each table entry records the colour
of a cell and a natural number. For a solution, rank white cells by distance from a root and
label painted cells of each numbered room bijectively by the indices below its clue. The
verifier checks that every non-root white cell has a white neighbour of smaller rank and that
each labelling is a bijection. A predecessor-closed list containing each loop bound lets it
quantify over indices by scanning frames, without iterating up to an arbitrary binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Heyawake

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-! ### Reading and testing decoded data

A raw computation must run in polynomial time even on malformed inputs. Its specification
only applies when decoding succeeds, including for noncanonical encodings. A loop extends
the input by pairing it with the current frame's payload.
-/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (v : A → B) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x a, bitDecode x = some a → bitDecode (f x) = some (v a)

private def Tests (p : A → Prop) : Prop :=
  ∃ f : List Bool → Bool, IsPolyTime f ∧ ∀ x a, bitDecode x = some a → (f x = true ↔ p a)

private theorem Reads.input : Reads (fun a : A => a) :=
  ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {v : A → B × C} (h : Reads v) : Reads (fun a => (v a).1) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun x a hx => (decode_pair_fields (e x a hx)).1⟩

private theorem Reads.snd {v : A → B × C} (h : Reads v) : Reads (fun a => (v a).2) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun x a hx => (decode_pair_fields (e x a hx)).2⟩

private theorem Reads.getD {v : A → List B} {j : A → ℕ} {d : B} (h : Reads v) (k : Reads j) :
    Reads (fun a => (v a).getD (j a) d) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, u⟩ := k
  refine ⟨_, polyIte (polyFrameLt hg hf) (polyFrameAt hg hf) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have hj : decodeNat (g x) = j a := Option.some.inj (u x a hx)
  dsimp only
  rw [frameLt_decode (e x a hx), ← hj]
  by_cases hl : decodeNat (g x) < (v a).length
  · simpa only [hl, decide_true, ite_true, List.getD_eq_getElem _ _ hl] using
      frameAt_decode (e x a hx) hl
  · simp [hl]

variable {p q : A → Prop} {m n : A → ℕ} {l : A → List B}

private theorem Tests.and (h : Tests p) (k : Tests q) : Tests (fun a => p a ∧ q a) := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, u⟩ := k
  exact ⟨_, combine Bool.and hf hg, fun x a hx => by rw [Bool.and_eq_true, e x a hx, u x a hx]⟩

private theorem Tests.or (h : Tests p) (k : Tests q) : Tests (fun a => p a ∨ q a) := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, u⟩ := k
  exact ⟨_, combine Bool.or hf hg, fun x a hx => by rw [Bool.or_eq_true, e x a hx, u x a hx]⟩

private theorem Tests.not (h : Tests p) : Tests (fun a => ¬p a) := by
  obtain ⟨_, hf, e⟩ := h
  refine ⟨_, polyNotB hf, fun x a hx => ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (e x a hx)

private theorem Tests.imp (h : Tests p) (k : Tests q) : Tests (fun a => p a → q a) := by
  simpa only [imp_iff_not_or] using h.not.or k

private theorem Tests.every {r : A → B → Prop} (h : Reads l)
    (k : Tests (fun z : A × B => r z.1 z.2)) : Tests (fun a => ∀ b ∈ l a, r a b) := by
  classical
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, u⟩ := k
  refine ⟨_, polyAllF (P := fun x y => g (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) (polyDecode polyEncode) hf, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (r a b)) (e x a hx) ?_, List.all_eq_true]
  · simp
  · intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact u _ (a, b) (by simp [bitDecode_prod_eq, undelimit_delimit, hx, hy])

private theorem Tests.some {r : A → B → Prop} (h : Reads l)
    (k : Tests (fun z : A × B => r z.1 z.2)) : Tests (fun a => ∃ b ∈ l a, r a b) := by
  simpa only [not_forall, not_not, exists_prop] using
    (Tests.every (r := fun a b => ¬r a b) h k.not).not

private theorem Tests.eq (h : Reads m) (k : Reads n) : Tests (fun a => m a = n a) := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, u⟩ := k
  refine ⟨_, polyNatEq hf hg, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e x a hx), Option.some.inj (u x a hx)]

private theorem Tests.succ (h : Reads m) (k : Reads n) : Tests (fun a => m a + 1 = n a) := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, u⟩ := k
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hf (polyConst [true]) hg, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e x a hx), Option.some.inj (u x a hx)]
  rfl

private theorem Tests.lt (h : Reads m) (k : Reads n) : Tests (fun a => m a < n a) := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, u⟩ := k
  refine ⟨_, polyNatLt hf hg, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e x a hx), Option.some.inj (u x a hx)]

private theorem Tests.le (h : Reads m) (k : Reads n) : Tests (fun a => m a ≤ n a) := by
  simpa only [not_lt] using (Tests.lt k h).not

private theorem Tests.len (h : Reads l) (k : Reads n) : Tests (fun a => (l a).length = n a) := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, u⟩ := k
  refine ⟨_, polyFrameCountEq hg hf, fun x a hx => ?_⟩
  rw [frameCountEq_decode (e x a hx), decide_eq_true_eq, Option.some.inj (u x a hx)]

private theorem Tests.index (h : Reads m) (k : Reads l) : Tests (fun a => m a < (l a).length) := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, u⟩ := k
  refine ⟨_, polyFrameLt hf hg, fun x a hx => ?_⟩
  rw [frameLt_decode (u x a hx), decide_eq_true_eq, Option.some.inj (e x a hx)]

private theorem Tests.flag {b : A → Bool} (h : Reads b) : Tests (fun a => b a = true) := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, polyHead hf, fun x a hx => by rw [bool_eq_of_decode (e x a hx), List.headD_cons]⟩

private theorem Tests.off {b : A → Bool} (h : Reads b) : Tests (fun a => b a = false) := by
  simpa only [Bool.not_eq_true] using (Tests.flag h).not

end

/-! ### The certificate checks -/

private abbrev Table := List (List (Bool × ℕ))
private abbrev Cert := List ℕ × Table
private abbrev Paint := ℕ → ℕ → Bool
private abbrev Labels := ℕ → ℕ → ℕ

private def entry (t : Table) (r c : ℕ) : Bool × ℕ := ((t.getD r []).getD c (false, 0))

private def Closed (l : List ℕ) : Prop :=
  ∀ n ∈ l, n = 0 ∨ ∃ m ∈ l, m + 1 = n

private def All (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ x ∈ l, x < n → P x
private def Any (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∃ x ∈ l, x < n ∧ P x

private def EveryCell (i : HeyawakeInstance) (l : List ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  All l (rows i) fun r => All l (cols i) (P r)

private def SomeCell (i : HeyawakeInstance) (l : List ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  Any l (rows i) fun r => Any l (cols i) (P r)

private def Shape (i : HeyawakeInstance) (l : List ℕ) : Prop :=
  0 < rows i ∧ 0 < cols i ∧ (∀ row ∈ i.1, ∃ n ∈ l, row.length = n ∧ cols i = n) ∧
    (∀ row ∈ i.1, ∀ k ∈ row, k < i.2.length) ∧
    (All l i.2.length fun k => SomeCell i l fun r c => roomOf i r c = k) ∧
    EveryCell i l fun a b => EveryCell i l fun u v =>
      roomOf i a b = roomOf i u v → EveryCell i l fun r c =>
      min a u ≤ r → r ≤ max a u → min b v ≤ c → c ≤ max b v → roomOf i r c = roomOf i a b

private def Neighbours (r c u v : ℕ) : Prop :=
  (r + 1 = u ∨ u + 1 = r) ∧ c = v ∨ (c + 1 = v ∨ v + 1 = c) ∧ r = u

private def Separate (i : HeyawakeInstance) (l : List ℕ) (p : Paint) : Prop :=
  EveryCell i l fun r c => p r c = true →
    (All l (rows i) fun u => r + 1 = u → p u c = false) ∧
    (All l (cols i) fun v => c + 1 = v → p r v = false)

private def Tree (i : HeyawakeInstance) (l : List ℕ) (p : Paint) (d : Labels) : Prop :=
  SomeCell i l fun a b => p a b = false ∧
    EveryCell i l fun r c => p r c = false → (r = a ∧ c = b) ∨
      SomeCell i l fun u v => p u v = false ∧ Neighbours r c u v ∧ d u v < d r c

private def Marked (i : HeyawakeInstance) (p : Paint) (k r c : ℕ) : Prop :=
  roomOf i r c = k ∧ p r c = true

private def Numbering (i : HeyawakeInstance) (l : List ℕ) (p : Paint) (d : Labels)
    (k n : ℕ) : Prop :=
  (∃ j ∈ l, n = j) ∧
  (EveryCell i l fun r c => Marked i p k r c → d r c < n ∧
    EveryCell i l fun u v => Marked i p k u v → d r c = d u v → r = u ∧ c = v) ∧
  (All l n fun j => SomeCell i l fun r c => Marked i p k r c ∧ d r c = j)

private def Counts (i : HeyawakeInstance) (l : List ℕ) (p : Paint) (d : Labels) : Prop :=
  All l i.2.length fun k => (i.2.getD k (false, 0)).1 = true →
    Numbering i l p d k (i.2.getD k (false, 0)).2

private def Line (l : List ℕ) (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) : Prop :=
  All l n fun a => All l n fun b => All l n fun c => a < b → b < c →
    (All l n fun t => a ≤ t → t ≤ c → p t = false) → f a = f b ∨ f a = f c ∨ f b = f c

private def Lines (i : HeyawakeInstance) (l : List ℕ) (p : Paint) : Prop :=
  (All l (rows i) fun r => Line l (cols i) (p r) (roomOf i r)) ∧
  (All l (cols i) fun c => Line l (rows i) (fun r => p r c) (fun r => roomOf i r c))

private def Valid (i : HeyawakeInstance) (l : List ℕ) (p : Paint) (d : Labels) : Prop :=
  Closed l ∧ (∃ j ∈ l, rows i = j) ∧ (∃ j ∈ l, cols i = j) ∧ (∃ j ∈ l, i.2.length = j) ∧
    Shape i l ∧ Separate i l p ∧ Tree i l p d ∧ Counts i l p d ∧ Lines i l p

private def Check (z : HeyawakeInstance × Cert) : Prop :=
  Valid z.1 z.2.1 (fun r c => (entry z.2.2 r c).1) (fun r c => (entry z.2.2 r c).2)

-- Decompose a bounded formula into the corresponding frame operations.
local macro "frame_test" : tactic => `(tactic|
  repeat' first
    | apply Tests.and | apply Tests.or | apply Tests.every | apply Tests.some | apply Tests.imp
    | apply Tests.index | apply Tests.lt | apply Tests.le | apply Tests.len | apply Tests.succ
    | apply Tests.eq | apply Tests.flag | apply Tests.off
    | exact Reads.input | apply Reads.const | apply Reads.getD | apply Reads.fst | apply Reads.snd)

private theorem testShape : Tests (fun z : HeyawakeInstance × Cert => Shape z.1 z.2.1) := by
  simp only [Shape, EveryCell, SomeCell, All, Any, rows, cols, List.headD_eq_getD, roomOf,
    min_le_iff, le_max_iff]
  frame_test

private theorem testCheck : Tests Check := by
  unfold Check Valid
  refine Tests.and ?_ (Tests.and ?_ (Tests.and ?_ (Tests.and ?_
    (Tests.and testShape (Tests.and ?_ (Tests.and ?_ (Tests.and ?_ ?_)))))))
  · unfold Closed
    frame_test
  · unfold rows
    frame_test
  · simp only [cols, List.headD_eq_getD]
    frame_test
  · frame_test
  · simp only [Separate, EveryCell, All, rows, cols, List.headD_eq_getD, entry]
    frame_test
  · simp only [Tree, Neighbours, EveryCell, SomeCell, All, Any, rows, cols, List.headD_eq_getD,
      entry]
    frame_test
  · simp only [Counts, Numbering, Marked, EveryCell, SomeCell, All, Any, rows, cols,
      List.headD_eq_getD, entry, roomOf]
    frame_test
  · simp only [Lines, Line, All, rows, cols, List.headD_eq_getD, entry, roomOf]
    frame_test

private theorem verifier : ∃ f : List Bool × List Bool → Bool, IsPolyTime f ∧
    ∀ x w, f (x, w) = true ↔ ∃ i t, bitDecode x = some i ∧ bitDecode w = some t ∧ Check (i, t) := by
  obtain ⟨g, hg, eg⟩ := testCheck
  have hi : PolyDecodable HeyawakeInstance := polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have ht : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_bool polyDecodable_nat)))
  let f := fun q : List Bool × List Bool => (bitDecode (α := HeyawakeInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨f, ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (ht _ hw))
      ((polyPack hx hw).comp hg)) ?_
    rintro ⟨x, w⟩
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode, f]
  · intro x w
    cases hx : bitDecode (α := HeyawakeInstance) x with
    | none => simp [f, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [f, hw]
      | some t =>
        simpa [f, hx, hw] using eg (delimit x ++ w) (i, t)
          (by rw [bitDecode_prod_eq, undelimit_delimit]; simp [hx, hw])

/-! ### Removing the bounds supplied by the certificate -/

variable {i : HeyawakeInstance} {l : List ℕ} {p : Paint} {d : Labels}

private theorem Closed.below (h : Closed l) {n : ℕ} (hn : n ∈ l) {m : ℕ} (hm : m < n) : m ∈ l := by
  refine Nat.decreasingInduction (motive := fun k _ => k ∈ l) ?_ hn hm.le
  intro k _ hk
  rcases h _ hk with h0 | ⟨j, hj, e⟩
  · omega
  · exact Nat.succ.inj e ▸ hj

private theorem all_iff (h : Closed l) {n : ℕ} (hn : n ∈ l) {P : ℕ → Prop} :
    All l n P ↔ ∀ x < n, P x :=
  ⟨fun f x hx => f x (h.below hn hx) hx, fun f x _ hx => f x hx⟩

private theorem any_iff (h : Closed l) {n : ℕ} (hn : n ∈ l) {P : ℕ → Prop} :
    Any l n P ↔ ∃ x < n, P x := by
  exact ⟨fun ⟨x, _, hx, e⟩ => ⟨x, hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, h.below hn hx, hx, e⟩⟩

private theorem shape_iff (h : Closed l) (hr : rows i ∈ l) (hc : cols i ∈ l)
    (hk : i.2.length ∈ l) : Shape i l ↔ WellFormed i := by
  have e (a : List ℕ) : (∃ n ∈ l, a.length = n ∧ cols i = n) ↔ a.length = cols i :=
    ⟨fun ⟨_, _, h₁, h₂⟩ => h₁.trans h₂.symm, fun ha => ⟨_, hc, ha, rfl⟩⟩
  simp only [Shape, WellFormed, EveryCell, SomeCell, all_iff h hr, all_iff h hc, all_iff h hk,
    any_iff h hr, any_iff h hc, e]

private theorem separate_iff (h : Closed l) (hr : rows i ∈ l) (hc : cols i ∈ l) :
    Separate i l p ↔ ∀ r < rows i, ∀ c < cols i, p r c = true →
      (r + 1 < rows i → p (r + 1) c = false) ∧ (c + 1 < cols i → p r (c + 1) = false) := by
  simp only [Separate, EveryCell, all_iff h hr, all_iff h hc]
  constructor
  · exact fun f r a c b e => ⟨fun t => (f r a c b e).1 _ t rfl, fun t => (f r a c b e).2 _ t rfl⟩
  · intro f r a c b e
    constructor
    · rintro _ t rfl
      exact (f r a c b e).1 t
    · rintro _ t rfl
      exact (f r a c b e).2 t

private theorem line_iff {n : ℕ} (h : Closed l) (hn : n ∈ l) {q : ℕ → Bool} {f : ℕ → ℕ} :
    Line l n q f ↔ ∀ a b c, a < b → b < c → c < n →
      (∀ t, a ≤ t → t ≤ c → q t = false) → f a = f b ∨ f a = f c ∨ f b = f c := by
  simp only [Line, all_iff h hn]
  constructor
  · intro g a b c hab hbc hc ht
    exact g a (by omega) b (by omega) c hc hab hbc fun t _ => ht t
  · intro g a _ b _ c hc hab hbc ht
    exact g a b c hab hbc hc fun t h₁ h₂ => ht t (by omega) h₁ h₂

/-! ### White cells and descending paths -/

private abbrev Cell (i : HeyawakeInstance) := Fin (rows i) × Fin (cols i)
private abbrev White (i : HeyawakeInstance) (p : Paint) := {x : Cell i | p x.1 x.2 = false}
private abbrev region (i : HeyawakeInstance) (p : Paint) :=
  (gridGraph (rows i) (cols i)).induce (White i p)

private theorem neighbours_iff (x y : White i p) :
    Neighbours x.val.1 x.val.2 y.val.1 y.val.2 ↔ (region i p).Adj x y := by
  simp only [Neighbours, region, SimpleGraph.induce_adj, gridGraph, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem tree_iff (h : Closed l) (hr : rows i ∈ l) (hc : cols i ∈ l) :
    Tree i l p d ↔ ∃ s : White i p, ∀ x : White i p, x = s ∨
      ∃ y : White i p, (region i p).Adj x y ∧ d y.val.1 y.val.2 < d x.val.1 x.val.2 := by
  simp only [Tree, SomeCell, EveryCell, any_iff h hr, any_iff h hc, all_iff h hr, all_iff h hc]
  constructor
  · rintro ⟨a, ha, b, hb, hs, step⟩
    refine ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), hs⟩, fun x => ?_⟩
    rcases step _ x.val.1.isLt _ x.val.2.isLt x.property with ⟨e, f⟩ | ⟨u, hu, v, hv, hw, adj, lt⟩
    · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext e) (Fin.ext f)))
    · exact Or.inr ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hw⟩, (neighbours_iff _ _).mp adj, lt⟩
  · rintro ⟨s, step⟩
    refine ⟨_, s.val.1.isLt, _, s.val.2.isLt, s.property, fun r hr' c hc' hw => ?_⟩
    let x : White i p := ⟨(⟨r, hr'⟩, ⟨c, hc'⟩), hw⟩
    rcases step x with e | ⟨y, adj, lt⟩
    · subst s
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨_, y.val.1.isLt, _, y.val.2.isLt, y.property,
        (neighbours_iff x y).mpr adj, lt⟩

private theorem connected_of_tree (h : Closed l) (hr : rows i ∈ l) (hc : cols i ∈ l)
    (ht : Tree i l p d) : (region i p).Connected := by
  obtain ⟨s, step⟩ := (tree_iff h hr hc).mp ht
  have reach (x : White i p) : (region i p).Reachable x s := by
    induction e : d x.val.1 x.val.2 using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases step x with rfl | ⟨y, adj, lt⟩
      · exact .refl _
      · exact adj.reachable.trans (ih _ (lt.trans_eq e) y rfl)
  have : Nonempty (White i p) := ⟨s⟩
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩

/-! ### Counting by labels -/

private def markedCells (i : HeyawakeInstance) (p : Paint) (k : ℕ) :=
  (Finset.range (rows i) ×ˢ Finset.range (cols i)).filter
    fun x => roomOf i x.1 x.2 = k ∧ p x.1 x.2 = true

private theorem mem_marked {k r c : ℕ} :
    (r, c) ∈ markedCells i p k ↔ r < rows i ∧ c < cols i ∧ Marked i p k r c := by
  simp only [markedCells, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc,
    Marked]

private theorem numbering_iff (h : Closed l) (hr : rows i ∈ l) (hc : cols i ∈ l) {k n : ℕ}
    (hn : n ∈ l) : Numbering i l p d k n ↔
      (∀ x ∈ markedCells i p k, d x.1 x.2 < n ∧
        ∀ y ∈ markedCells i p k, d x.1 x.2 = d y.1 y.2 → x = y) ∧
      ∀ j < n, ∃ x ∈ markedCells i p k, d x.1 x.2 = j := by
  simp only [Numbering, EveryCell, SomeCell, all_iff h hr, all_iff h hc, all_iff h hn,
    any_iff h hr, any_iff h hc, Prod.forall, Prod.exists, mem_marked, Prod.mk.injEq]
  constructor
  · rintro ⟨-, inj, surj⟩
    constructor
    · rintro r c ⟨a, b, m⟩
      refine ⟨(inj r a c b m).1, ?_⟩
      rintro u v ⟨a', b', m'⟩
      exact (inj r a c b m).2 u a' v b' m'
    · intro j hj
      obtain ⟨r, a, c, b, m, e⟩ := surj j hj
      exact ⟨r, c, ⟨a, b, m⟩, e⟩
  · rintro ⟨inj, surj⟩
    refine ⟨⟨n, hn, rfl⟩, ?_, ?_⟩
    · intro r a c b m
      obtain ⟨lt, eq⟩ := inj r c ⟨a, b, m⟩
      exact ⟨lt, fun u a' v b' m' => eq u v ⟨a', b', m'⟩⟩
    · intro j hj
      obtain ⟨r, c, ⟨a, b, m⟩, e⟩ := surj j hj
      exact ⟨r, a, c, b, m, e⟩

private theorem card_of_numbering (h : Closed l) (hr : rows i ∈ l) (hc : cols i ∈ l) {k n : ℕ}
    (e : Numbering i l p d k n) : (markedCells i p k).card = n := by
  obtain ⟨j, hj, rfl⟩ := e.1
  obtain ⟨inj, surj⟩ := (numbering_iff h hr hc hj).mp e
  refine (Finset.card_bij (t := Finset.range n) (fun x _ => d x.1 x.2)
    (fun x hx => Finset.mem_range.mpr (inj x hx).1) (fun x hx => (inj x hx).2) ?_).trans
    (Finset.card_range _)
  intro b hb
  obtain ⟨x, hx, eq⟩ := surj b (Finset.mem_range.mp hb)
  exact ⟨x, hx, eq⟩

private theorem sound (hv : Valid i l p d) : WellFormed i ∧ HeyawakeFeasible i := by
  obtain ⟨h, ⟨_, hr, rfl⟩, ⟨_, hc, rfl⟩, ⟨_, hk, rfl⟩, sh, sep, tree, counts, lines⟩ := hv
  refine ⟨(shape_iff h hr hc hk).mp sh, p, (separate_iff h hr hc).mp sep,
    connected_of_tree h hr hc tree, ?_, ?_⟩
  · intro k hkl flag
    exact card_of_numbering h hr hc ((all_iff h hk).mp counts k hkl flag)
  · simpa only [Lines, all_iff h hr, all_iff h hc, line_iff h hr, line_iff h hc] using lines

/-! ### Constructing a short certificate -/

private theorem card_marked_le (i : HeyawakeInstance) (p : Paint) (k : ℕ) :
    (markedCells i p k).card ≤ rows i * cols i := by
  simpa only [markedCells, Finset.card_product, Finset.card_range] using
    Finset.card_filter_le (Finset.range (rows i) ×ˢ Finset.range (cols i))
      (fun x => roomOf i x.1 x.2 = k ∧ p x.1 x.2 = true)

-- The two kinds of labels occupy disjoint cells. No ordering of the painted cells is required.
private theorem labels (s : White i p) :
    ∃ d : Labels, (∀ r c, d r c ≤ rows i * cols i) ∧
      (∀ x : White i p, d x.val.1 x.val.2 = (region i p).dist s x) ∧
      ∀ k, ∀ x : markedCells i p k, d x.val.1 x.val.2 = ((markedCells i p k).equivFin x).val := by
  classical
  let d : Labels := fun r c =>
    if hw : r < rows i ∧ c < cols i ∧ p r c = false then
      (region i p).dist s ⟨(⟨r, hw.1⟩, ⟨c, hw.2.1⟩), hw.2.2⟩
    else if hm : (r, c) ∈ markedCells i p (roomOf i r c) then
      ((markedCells i p (roomOf i r c)).equivFin ⟨(r, c), hm⟩).val
    else 0
  refine ⟨d, ?_, ?_, ?_⟩
  · intro r c
    have hd (x : White i p) : (region i p).dist s x ≤ rows i * cols i := by
      by_cases hx : (region i p).Reachable s x
      · obtain ⟨q, hq, eq⟩ := hx.exists_path_of_dist
        have hcard : Fintype.card (White i p) ≤ Fintype.card (Cell i) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        rw [← eq]
        exact hq.length_lt.le.trans (hcard.trans (by simp [Cell]))
      · simp [SimpleGraph.dist_eq_zero_of_not_reachable hx]
    unfold d
    split
    · exact hd _
    · split
      · exact (Fin.isLt _).le.trans (card_marked_le _ _ _)
      · exact Nat.zero_le _
  · intro x
    exact dite_eq_left (show x.val.1.val < rows i ∧ x.val.2.val < cols i ∧ p x.val.1 x.val.2 = false
      from ⟨x.val.1.isLt, x.val.2.isLt, x.property⟩)
  · rintro k ⟨⟨r, c⟩, hx⟩
    obtain ⟨_, _, eq, hp⟩ := mem_marked.mp hx
    subst k
    dsimp only [d]
    rw [dite_eq_right (by simp [hp]), dite_eq_left hx]

private theorem valid_of_solves (hw : WellFormed i) (hp : Solves i p)
    (h : Closed l) (hr : rows i ∈ l) (hc : cols i ∈ l) (hk : i.2.length ∈ l)
    (hsize : ∀ n ≤ rows i * cols i, n ∈ l) :
    ∃ d : Labels, (∀ r c, d r c ≤ rows i * cols i) ∧ Valid i l p d := by
  obtain ⟨sep, conn, count, lines⟩ := hp
  obtain ⟨s⟩ := conn.nonempty
  obtain ⟨d, hd, white, black⟩ := labels (i := i) (p := p) s
  refine ⟨d, hd, h, ⟨_, hr, rfl⟩, ⟨_, hc, rfl⟩, ⟨_, hk, rfl⟩, (shape_iff h hr hc hk).mpr hw,
    (separate_iff h hr hc).mpr sep, (tree_iff h hr hc).mpr ⟨s, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases e : x = s
    · exact Or.inl e
    obtain ⟨y, adj, eq⟩ := SimpleGraph.exists_parent (G := region i p) conn e
    exact Or.inr ⟨y, adj, by rw [white, white, ← eq]; exact Nat.lt_succ_self _⟩
  · rw [Counts, all_iff h hk]
    intro k hkl flag
    rw [← show (markedCells i p k).card = _ from count k hkl flag]
    apply (numbering_iff h hr hc (hsize _ (card_marked_le i p k))).mpr
    constructor
    · intro x hx
      rw [black k ⟨x, hx⟩]
      refine ⟨Fin.isLt _, fun y hy => ?_⟩
      rw [black k ⟨y, hy⟩]
      exact fun eq => congrArg Subtype.val ((markedCells i p k).equivFin.injective (Fin.ext eq))
    · intro j hj
      obtain ⟨x, hx⟩ := (markedCells i p k).equivFin.surjective ⟨j, hj⟩
      exact ⟨x.val, x.property, (black k x).trans (congrArg Fin.val hx)⟩
  · simpa only [Lines, all_iff h hr, all_iff h hc, line_iff h hr, line_iff h hc] using lines

-- Passing to a finite table does not change any of the inspected entries.
private def tabulate (i : HeyawakeInstance) (p : Paint) (d : Labels) : Table :=
  List.ofFn fun r : Fin (rows i) => List.ofFn fun c : Fin (cols i) => (p r c, d r c)

private theorem entry_tabulate (r : Fin (rows i)) (c : Fin (cols i)) :
    entry (tabulate i p d) r c = (p r c, d r c) := by
  simp [entry, tabulate, List.getD_eq_getElem?_getD, r.isLt, c.isLt]

private theorem check_tabulate (hv : Valid i l p d) : Check (i, l, tabulate i p d) := by
  have h := hv.1
  obtain ⟨_, hr, rfl⟩ := hv.2.1
  obtain ⟨_, hc, rfl⟩ := hv.2.2.1
  have fa {n} (hn : n ∈ l) {P : ℕ → Prop} : All l n P ↔ ∀ x : Fin n, P x := by
    rw [all_iff h hn]
    exact ⟨fun f x => f x x.isLt, fun f x hx => f ⟨x, hx⟩⟩
  have ex {n} (hn : n ∈ l) {P : ℕ → Prop} : Any l n P ↔ ∃ x : Fin n, P x := by
    rw [any_iff h hn]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩, fun ⟨x, e⟩ => ⟨x, x.isLt, e⟩⟩
  simpa only [Check, Valid, Separate, Tree, Counts, Numbering, Marked, Lines, Line, EveryCell,
    SomeCell, fa hr, fa hc, ex hr, ex hc, entry_tabulate] using hv

private theorem area_le {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i) :
    rows i * cols i ≤ x.length := by
  have hl := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
    (decode_pair_fields hx).1
  have eq : i.1.map List.length = i.1.map (fun _ => cols i) :=
    List.map_congr_left hw.2.2.1
  rw [eq, List.map_const', List.sum_replicate_nat] at hl
  exact hl.trans (by have := length_frames x; omega)

-- With `n = |x| + 1`, the index list has length `n` and each table dimension is at most `n`.
-- Framing a payload of length `b` costs `2 * b + 1` bits.
private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X + 1
  Polynomial.C 2 * (n * (Polynomial.C 2 * n + 1)) + 1 +
    n * (Polynomial.C 2 * (n * (Polynomial.C 2 * (n + Polynomial.C 3) + 1)) + 1)

private theorem complete {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hp : Solves i p) : ∃ t : Cert, (bitEncode t).length ≤ bound.eval x.length ∧ Check (i, t) := by
  let n := x.length + 1
  let l := List.range n
  have ha := area_le hx hw
  have hr : rows i < n := Nat.lt_succ_of_le (decoded_fst_list_length_le hx)
  have hc : cols i < n := Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hw.1).trans ha)
  have hk : i.2.length < n := Nat.lt_succ_of_le (decoded_snd_list_length_le hx)
  have cl : Closed l := by
    intro j hj
    cases j with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hj)), rfl⟩
  obtain ⟨d, hd, hv⟩ := valid_of_solves hw hp cl (List.mem_range.mpr hr) (List.mem_range.mpr hc)
    (List.mem_range.mpr hk) (fun _ h => List.mem_range.mpr (Nat.lt_succ_of_le (h.trans ha)))
  refine ⟨(l, tabulate i p d), ?_, check_tabulate hv⟩
  have hl := bounded_nat_list_encode_length_le l n (List.length_range.le)
    (fun _ h => List.mem_range.mp h)
  have he (b : Bool) (r c : ℕ) : (bitEncode (b, d r c)).length ≤ n + 3 := by
    change (delimit [b] ++ bitEncode (d r c)).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
      BinaryNatEncoding.length_bitEncode]
    have hs : (d r c).size ≤ n :=
      Nat.size_le.mpr (lt_trans (Nat.lt_succ_of_le ((hd r c).trans ha)) Nat.lt_two_pow_self)
    omega
  have ht : (bitEncode (tabulate i p d)).length ≤ n * (2 * (n * (2 * (n + 3) + 1)) + 1) := by
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le (n * (2 * (n + 3) + 1))
      (tabulate i p d) ?_).trans (Nat.mul_le_mul_right _ (by simpa [tabulate] using hr.le))
    intro row hrow
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le (n + 3) _ ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hc.le))
    intro e he'
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he'
    exact he _ _ _
  change (delimit (bitEncode l) ++ bitEncode (tabulate i p d)).length ≤ _
  rw [List.length_append, length_delimit]
  simpa [bound, n] using Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1) ht

/-- **HEYAWAKE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem heyawake_mem_NP : heyawakeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨f, hf, ef⟩ := verifier
  refine ⟨bound, f, hf, fun x => ?_⟩
  cases hx : bitDecode (α := HeyawakeInstance) x with
  | none => simp [heyawakeDec, hx, ef]
  | some i =>
    simp only [heyawakeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, p, hp⟩
      obtain ⟨t, ht, hv⟩ := complete hx hw hp
      exact ⟨bitEncode t, ht, (ef _ _).mpr ⟨i, t, hx, bitDecode_bitEncode _, hv⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, t, hj, -, hv⟩ := (ef x w).mp hw
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact sound (i := j) (l := t.1) (p := fun r c => (entry t.2 r c).1)
        (d := fun r c => (entry t.2 r c).2) hv

end MetaMathlibExt.Complexity.NPComplete.Heyawake
