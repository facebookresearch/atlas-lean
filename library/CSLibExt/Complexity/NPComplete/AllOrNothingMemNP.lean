/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AllOrNothingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Fintype.Prod

/-!
# All or Nothing belongs to NP

The certificate gives the column count, a list of indices, a grid of distances to a root in
each region and the support of a cycle (including the repeated endpoint). The list of indices
starts the verifier's bounded quantifiers: it contains zero and is closed under successor up to
each required bound. In particular no loop runs for a number of steps given in binary.

The checks on decoded objects are realised on arbitrary encodings by composing frame loops.
The distance checks certify region connectivity, and comparing entry positions in the support
checks the restriction on how often a region can be entered.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AllOrNothing

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reading fields and testing predicates on decoded data -/

private abbrev Bits := List Bool

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- These specifications require correctness on all encodings of a value, not just `bitEncode`.
private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → (r x = true ↔ P a)

private theorem readsSelf : Reads (fun a : A => a) :=
  ⟨fun x => x, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem readsConst (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem readsFst {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (e x a hx)).1⟩

private theorem readsSnd {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (e x a hx)).2⟩

private theorem decode_pack {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode p, bitDecode q with
      | some a, some b => some (a, b)
      | _, _ => none) = some (a, b)
  simp [hx, hy]

private theorem readsPair {f : A → B} {g : A → C} (h : Reads f) (k : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  exact ⟨_, polyPack hr hs, fun x a hx => decode_pack (e x a hx) (d x a hx)⟩

private theorem readsAt {f : A → List B} {g : A → ℕ} (b : B) (h : Reads f) (k : Reads g) :
    Reads (fun a => (f a).getD (g a) b) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst (bitEncode b)),
    fun x a hx => ?_⟩
  have hg : decodeNat (s x) = g a := Option.some.inj (d x a hx)
  dsimp only
  rw [frameLt_decode (e x a hx), ← hg]
  split
  · rename_i hl
    have lt := of_decide_eq_true hl
    simpa [List.getD, lt] using frameAt_decode (e x a hx) lt
  · rename_i hl
    have ge : (f a).length ≤ decodeNat (s x) := by simpa using hl
    simp [List.getD, List.getElem?_eq_none ge]

private theorem readsTail {f : A → List B} (h : Reads f) : Reads (fun a => (f a).tail) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, hr.comp polyAfterFrame, fun x a hx => ?_⟩
  specialize e x a hx
  change bitDecode (afterFrame (r x)) = some (f a).tail
  cases hu : undelimit (r x) with
  | none =>
    by_cases h0 : r x = []
    · rw [h0] at e ⊢
      have hn : f a = [] := (Option.some.inj e).symm
      rw [hn]; rfl
    · rw [decode_list_none_of_undelimit_none h0 hu] at e
      contradiction
  | some pr =>
    obtain ⟨p, q⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he, afterFrame_delimit]
    rw [he, decode_list_delimit] at e
    obtain ⟨b, -, hq⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨l, hl, hla⟩ := Option.map_eq_some_iff.mp hq
    simpa [← hla] using hl

private theorem testsAnd {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun a => P a ∧ Q a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  exact ⟨_, combine Bool.and hr hs, fun x a hx => by simp [e x a hx, d x a hx]⟩

private theorem testsOr {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun a => P a ∨ Q a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  exact ⟨_, combine Bool.or hr hs, fun x a hx => by simp [e x a hx, d x a hx]⟩

private theorem testsNot {P : A → Prop} (h : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyNotB hr, fun x a hx => by simp [← e x a hx]⟩

private theorem testsImp {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using testsOr (testsNot h) k

private theorem testsAll {f : A → List B} {P : A → B → Prop} (h : Reads f)
    (k : Tests (fun ab : A × B => P ab.1 ab.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun x y => s (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hs) hid hr, fun x a hx => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (e x a hx)]
  · simp
  intro y b hy
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact d _ (a, b) (decode_pack hx hy)

private theorem testsEx {f : A → List B} {P : A → B → Prop} (h : Reads f)
    (k : Tests (fun ab : A × B => P ab.1 ab.2)) : Tests (fun a => ∃ b ∈ f a, P a b) := by
  simpa only [not_forall, Classical.not_not, exists_prop] using
    testsNot (testsAll (P := fun a b => ¬ P a b) h (testsNot k))

private theorem testsEq {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  refine ⟨_, polyNatEq hr hs, fun x a hx => ?_⟩
  rw [decide_eq_true_iff, show decodeNat (r x) = f a from Option.some.inj (e x a hx),
    show decodeNat (s x) = g a from Option.some.inj (d x a hx)]

private theorem testsLt {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  refine ⟨_, polyNatLt hr hs, fun x a hx => ?_⟩
  rw [decide_eq_true_iff, show decodeNat (r x) = f a from Option.some.inj (e x a hx),
    show decodeNat (s x) = g a from Option.some.inj (d x a hx)]

private theorem testsSucc {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => f a + 1 = g a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hr (polyConst [true]) hs,
    fun x a hx => ?_⟩
  rw [decide_eq_true_iff, show decodeNat (r x) = f a from Option.some.inj (e x a hx),
    show decodeNat (s x) = g a from Option.some.inj (d x a hx)]
  rfl

private theorem testsLen {f : A → List B} {g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => (f a).length = g a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  refine ⟨_, polyFrameCountEq hs hr, fun x a hx => ?_⟩
  rw [frameCountEq_decode (e x a hx), decide_eq_true_iff,
    show decodeNat (s x) = g a from Option.some.inj (d x a hx)]

private theorem testsIndex {g : A → ℕ} {f : A → List B} (k : Reads g) (h : Reads f) :
    Tests (fun a => g a < (f a).length) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, d⟩ := k
  refine ⟨_, polyFrameLt hs hr, fun x a hx => ?_⟩
  rw [frameLt_decode (e x a hx), decide_eq_true_iff,
    show decodeNat (s x) = g a from Option.some.inj (d x a hx)]

/-! ### The certificate and its checks -/

private abbrev Point := ℕ × ℕ
private abbrev Table := List (List ℕ)
private abbrev Cert := ℕ × List ℕ × Table × List Point

private def lookup (t : Table) (x : Point) := (t.getD x.1 []).getD x.2 0

private def near (x y : Point) : Prop :=
  ((x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ x.2 = y.2) ∨
  ((x.2 + 1 = y.2 ∨ y.2 + 1 = x.2) ∧ x.1 = y.1)

private def shape (i : AllOrNothingInstance) (w : ℕ) : Prop :=
  0 < i.2.length ∧ 0 < w ∧ (∀ row ∈ i.2, row.length = w) ∧
    ∀ row ∈ i.2, ∀ k ∈ row, k < i.1

private def covers (i : AllOrNothingInstance) (w : ℕ) (U : List ℕ) (p : List Point) : Prop :=
  (∃ n ∈ U, n = 0) ∧ ∀ n ∈ U, (n < i.1 ∨ n < i.2.length ∨ n < w ∨ n < p.length) →
    ∃ m ∈ U, n + 1 = m

private def every (U : List ℕ) (n : ℕ) (P : ℕ → Prop) := ∀ j ∈ U, j < n → P j

private def eachCell (U : List ℕ) (i : AllOrNothingInstance) (w : ℕ) (P : Point → Prop) :=
  every U i.2.length fun r => every U w fun c => P (r, c)

private def someCell (U : List ℕ) (i : AllOrNothingInstance) (w : ℕ) (P : Point → Prop) :=
  ¬ eachCell U i w (fun x => ¬ P x)

private def connectedCheck (i : AllOrNothingInstance) (w : ℕ) (U : List ℕ) (D : Table) :=
  every U i.1 fun k => someCell U i w fun root => lookup i.2 root = k ∧
    eachCell U i w fun x => lookup i.2 x = k → x = root ∨
      someCell U i w fun y => lookup i.2 y = k ∧ near x y ∧ lookup D y < lookup D x

private def pt (p : List Point) (j : ℕ) := p.getD j (0, 0)

private def cycleCheck (i : AllOrNothingInstance) (w : ℕ) (U : List ℕ) (p : List Point) :=
  3 < p.length ∧ (∀ x ∈ p, x.1 < i.2.length ∧ x.2 < w) ∧
    (every U p.length fun j => ¬ j < p.tail.length → pt p j = pt p 0) ∧
    (every U p.tail.length fun j => near (pt p j) (pt p.tail j)) ∧
    every U p.tail.length fun j => every U p.tail.length fun k => pt p.tail j = pt p.tail k → j = k

private def visited (p : List Point) (x : Point) := ∃ y ∈ p, y = x

private def regionCheck (i : AllOrNothingInstance) (w : ℕ) (U : List ℕ) (p : List Point) :=
  eachCell U i w fun x => eachCell U i w fun y =>
    (lookup i.2 x = lookup i.2 y → visited p x → visited p y) ∧
    (near x y → ¬ lookup i.2 x = lookup i.2 y → visited p x ∨ visited p y)

private def enters (t : Table) (p : List Point) (k j : ℕ) :=
  lookup t (pt p.tail j) = k ∧ ¬ lookup t (pt p j) = k

private def entryCheck (i : AllOrNothingInstance) (U : List ℕ) (p : List Point) :=
  every U i.1 fun k => every U p.tail.length fun j => every U p.tail.length fun l =>
    enters i.2 p k j → enters i.2 p k l → j = l

private def check (i : AllOrNothingInstance) (c : Cert) :=
  shape i c.1 ∧ covers i c.1 c.2.1 c.2.2.2 ∧ connectedCheck i c.1 c.2.1 c.2.2.1 ∧
    cycleCheck i c.1 c.2.1 c.2.2.2 ∧ regionCheck i c.1 c.2.1 c.2.2.2 ∧ entryCheck i c.2.1 c.2.2.2

private theorem testsPoint {f g : A → Point} (h : Reads f) (k : Reads g) :
    Tests (fun a => f a = g a) := by
  simp only [Prod.ext_iff]
  exact testsAnd (testsEq (readsFst h) (readsFst k)) (testsEq (readsSnd h) (readsSnd k))

private theorem testsNear {f g : A → Point} (h : Reads f) (k : Reads g) :
    Tests (fun a => near (f a) (g a)) := by
  have h₁ := readsFst h
  have h₂ := readsSnd h
  have k₁ := readsFst k
  have k₂ := readsSnd k
  exact testsOr (testsAnd (testsOr (testsSucc h₁ k₁) (testsSucc k₁ h₁)) (testsEq h₂ k₂))
    (testsAnd (testsOr (testsSucc h₂ k₂) (testsSucc k₂ h₂)) (testsEq h₁ k₁))

private theorem readsLookup {f : A → Table} {g : A → Point} (h : Reads f) (k : Reads g) :
    Reads (fun a => lookup (f a) (g a)) :=
  readsAt 0 (readsAt [] h (readsFst k)) (readsSnd k)

-- Compose the preceding rules from the outside in. Quantifiers introduce a pair containing
-- the previous environment and the current list element.
local macro "check_poly" : tactic => `(tactic|
  repeat' first
    | exact readsSelf
    | apply readsConst
    | apply readsFst
    | apply readsSnd
    | apply readsTail
    | apply readsLookup
    | apply readsAt
    | apply readsPair
    | apply testsAnd
    | apply testsOr
    | apply testsNot
    | apply testsImp
    | apply testsAll
    | apply testsEx
    | apply testsNear
    | apply testsPoint
    | apply testsSucc
    | apply testsLen
    | apply testsIndex
    | apply testsEq
    | apply testsLt)

private abbrev Input := AllOrNothingInstance × Cert

private theorem testsShape : Tests (fun q : Input => shape q.1 q.2.1) := by
  unfold shape
  check_poly

private theorem testsCovers : Tests (fun q : Input => covers q.1 q.2.1 q.2.2.1 q.2.2.2.2) := by
  unfold covers
  check_poly

private theorem testsConnected : Tests (fun q : Input =>
    connectedCheck q.1 q.2.1 q.2.2.1 q.2.2.2.1) := by
  unfold connectedCheck someCell eachCell every
  check_poly

private theorem testsCycle : Tests (fun q : Input => cycleCheck q.1 q.2.1 q.2.2.1 q.2.2.2.2) := by
  unfold cycleCheck every pt
  check_poly

private theorem testsRegion : Tests (fun q : Input => regionCheck q.1 q.2.1 q.2.2.1 q.2.2.2.2) := by
  unfold regionCheck eachCell every visited
  check_poly

private theorem testsEntry : Tests (fun q : Input => entryCheck q.1 q.2.2.1 q.2.2.2.2) := by
  unfold entryCheck every enters pt
  check_poly

private theorem testsCheck : Tests (fun q : Input => check q.1 q.2) :=
  testsAnd testsShape (testsAnd testsCovers (testsAnd testsConnected
    (testsAnd testsCycle (testsAnd testsRegion testsEntry))))

/-! ### Quantification over cells and regions -/

private abbrev Cell (i : AllOrNothingInstance) := Fin (rows i) × Fin (cols i)

variable {i : AllOrNothingInstance} {U : List ℕ} {D : Table} {p : List Point}

private def coord (x : Cell i) : Point := (x.1, x.2)

private theorem coord_inj {x y : Cell i} : coord x = coord y ↔ x = y := by
  simp [coord, Prod.ext_iff, Fin.ext_iff]

private theorem near_coord (x y : Cell i) : near (coord x) (coord y) ↔ (Grid i).Adj x y := by
  simp [near, coord, Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem lookup_coord (x : Cell i) : lookup i.2 (coord x) = region i x := rfl

private theorem width_eq {w : ℕ} (h : shape i w) : w = cols i := by
  unfold cols
  exact (h.2.2.1 _ (by cases he : i.2 with
    | nil => simpa [he] using h.1
    | cons => simp)).symm

private theorem covers_mem (h : covers i (cols i) U p) {n : ℕ}
    (hn : n < i.1 ∨ n < rows i ∨ n < cols i ∨ n < p.length) : n ∈ U := by
  induction n with
  | zero => obtain ⟨_, hm, rfl⟩ := h.1; exact hm
  | succ n ih =>
    unfold rows at *
    obtain ⟨_, hm, he⟩ := h.2 n (ih (by omega)) (by omega)
    exact he.symm ▸ hm

private theorem every_iff {n : ℕ} (h : ∀ j < n, j ∈ U) (P : ℕ → Prop) :
    every U n P ↔ ∀ j < n, P j :=
  ⟨fun e j hj => e j (h j hj) hj, fun e j _ hj => e j hj⟩

private theorem eachCell_iff (h : covers i (cols i) U p) (P : Point → Prop) :
    eachCell U i (cols i) P ↔ ∀ x : Cell i, P (coord x) := by
  constructor
  · intro e x
    exact e x.1 (covers_mem h (.inr (.inl x.1.isLt))) x.1.isLt x.2
      (covers_mem h (.inr (.inr (.inl x.2.isLt)))) x.2.isLt
  · intro e r _ hr c _ hc
    exact e (⟨r, hr⟩, ⟨c, hc⟩)

private theorem someCell_iff (h : covers i (cols i) U p) (P : Point → Prop) :
    someCell U i (cols i) P ↔ ∃ x : Cell i, P (coord x) := by
  simp [someCell, eachCell_iff h]

private def rooted (i : AllOrNothingInstance) (D : Table) :=
  ∀ k < i.1, ∃ r : Cell i, region i r = k ∧ ∀ x : Cell i, region i x = k → x = r ∨
    ∃ y : Cell i, region i y = k ∧ (Grid i).Adj x y ∧ lookup D (coord y) < lookup D (coord x)

private theorem connectedCheck_iff (h : covers i (cols i) U p) :
    connectedCheck i (cols i) U D ↔ rooted i D := by
  have hk : ∀ j < i.1, j ∈ U := fun _ hj => covers_mem h (.inl hj)
  simp only [connectedCheck, every_iff hk, someCell_iff h, eachCell_iff h, lookup_coord,
    coord_inj, near_coord, rooted]

private abbrev Part (i : AllOrNothingInstance) (k : ℕ) := {x : Cell i // region i x = k}

private abbrev partGraph (i : AllOrNothingInstance) (k : ℕ) : SimpleGraph (Part i k) :=
  (Grid i).induce {x | region i x = k}

private theorem wellFormed_of_rooted (hs : shape i (cols i)) (hr : rooted i D) : WellFormed i := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, fun k hk => ?_⟩
  obtain ⟨r, hkr, ht⟩ := hr k hk
  let root : Part i k := ⟨r, hkr⟩
  have reach : ∀ x : Part i k, (partGraph i k).Reachable x root := by
    intro x
    induction hd : lookup D (coord x.val) using Nat.strong_induction_on generalizing x with
    | _ d ih =>
      rcases ht x x.property with he | ⟨y, hy, ha, hl⟩
      · rw [show x = root from Subtype.ext he]
      · have adj : (partGraph i k).Adj x ⟨y, hy⟩ := ha
        exact adj.reachable.trans (ih _ (hl.trans_eq hd) ⟨y, hy⟩ rfl)
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (reach x).trans (reach y).symm, ⟨root⟩⟩

private def tableOf (d : Cell i → ℕ) : Table :=
  List.ofFn fun r => List.ofFn fun c => d (r, c)

private theorem lookup_tableOf (d : Cell i → ℕ) (x : Cell i) :
    lookup (tableOf d) (coord x) = d x := by
  simp [lookup, tableOf, coord, List.getD, x.1.isLt, x.2.isLt]

private theorem exists_depth (h : WellFormed i) :
    ∃ d : Cell i → ℕ, rooted i (tableOf d) ∧ ∀ x, d x < Fintype.card (Cell i) := by
  classical
  have conn : ∀ k < i.1, (partGraph i k).Connected := h.2.2.2.2
  let root (k : ℕ) (hk : k < i.1) : Part i k := Classical.choice (conn k hk).nonempty
  let d (x : Cell i) := if hk : region i x < i.1 then
    (partGraph i (region i x)).dist (root _ hk) ⟨x, rfl⟩ else 0
  have hd (k : ℕ) (hk : k < i.1) (x : Cell i) (hx : region i x = k) :
      d x = (partGraph i k).dist (root k hk) ⟨x, hx⟩ := by
    subst k
    simp only [d, dite_eq_left hk]
  refine ⟨d, ?_, ?_⟩
  · intro k hk
    refine ⟨(root k hk).val, (root k hk).property, fun x hx => ?_⟩
    by_cases he : x = (root k hk).val
    · exact .inl he
    have hn : (⟨x, hx⟩ : Part i k) ≠ root k hk := fun e => he (congrArg Subtype.val e)
    obtain ⟨y, ha, hy⟩ := SimpleGraph.exists_parent (conn k hk) hn
    refine .inr ⟨y.val, y.property, ha, ?_⟩
    rw [lookup_tableOf, lookup_tableOf, hd k hk _ y.property, hd k hk _ hx]
    exact Nat.lt_of_succ_le hy.le
  · intro x
    by_cases hk : region i x < i.1
    · rw [hd _ hk _ rfl]
      obtain ⟨q, hq, hlen⟩ := ((conn _ hk).preconnected (root _ hk) ⟨x, rfl⟩).exists_path_of_dist
      rw [← hlen]
      exact hq.length_lt.trans_le (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    · simp only [d, dite_eq_right hk]
      exact Fintype.card_pos_iff.mpr ⟨x⟩

/-! ### Recovering the cycle -/

private theorem points_of_bounds (h : ∀ x ∈ p, x.1 < rows i ∧ x.2 < cols i) :
    ∃ l : List (Cell i), p = l.map coord := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons x p ih =>
    obtain ⟨hr, hc⟩ := h x (by simp)
    obtain ⟨l, rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨(⟨x.1, hr⟩, ⟨x.2, hc⟩) :: l, rfl⟩

private theorem pt_map {l : List (Cell i)} {j : ℕ} (hj : j < l.length) :
    pt (l.map coord) j = coord l[j] := by
  simp [pt, List.getD, hj]

private theorem cycle_of_check (hu : covers i (cols i) U p)
    (h : cycleCheck i (cols i) U p) :
    ∃ u, ∃ c : (Grid i).Walk u u, c.IsCycle ∧ p = c.support.map coord := by
  obtain ⟨hlen, hb, hclose, ha, hd⟩ := h
  obtain ⟨l, rfl⟩ := points_of_bounds (i := i) hb
  rw [List.length_map] at hlen
  have inU (j : ℕ) (hj : j < l.length) : j ∈ U :=
    covers_mem hu (.inr (.inr (.inr (by simpa using hj))))
  rw [List.length_map, ← List.map_tail] at hclose
  rw [← List.map_tail, List.length_map] at ha
  rw [← List.map_tail, List.length_map] at hd
  have hn : l ≠ [] := by intro he; simp [he] at hlen
  have he : l.getLast hn = l.head hn := by
    have hl : l.length - 1 < l.length := by omega
    have eq := hclose _ (inU _ hl) hl (by simp)
    rw [pt_map hl, pt_map (by omega), coord_inj] at eq
    simpa only [List.getLast_eq_getElem, List.head_eq_getElem] using eq
  have chain : l.IsChain (Grid i).Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have lt : j < l.tail.length := by simp; omega
    have adj := ha j (inU j (by omega)) lt
    dsimp only at adj
    rw [pt_map (by omega), pt_map lt, near_coord, List.getElem_tail] at adj
    exact adj
  have nd : l.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have sub : l.tail.length ≤ l.length := by simp
    apply Fin.ext
    apply hd a (inU a (ha.trans_le sub)) ha b (inU b (hb.trans_le sub)) hb
    rw [pt_map ha, pt_map hb, coord_inj]
    exact hab
  let c := (SimpleGraph.Walk.ofSupport l hn chain).copy rfl he
  have hs : c.support = l := by simp [c]
  have hc : 3 ≤ c.length := by rw [← hs, SimpleGraph.Walk.length_support] at hlen; omega
  refine ⟨_, c, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hc⟩, by rw [hs]⟩
  rw [SimpleGraph.Walk.isPath_def, c.support_tail_of_not_nil
    (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)), hs]
  exact nd

variable {u : Cell i} {c : (Grid i).Walk u u}

private theorem cycle_passes (hc : c.IsCycle) :
    cycleCheck i (cols i) U (c.support.map coord) := by
  obtain ⟨hp, hl⟩ := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc
  rw [SimpleGraph.Walk.isPath_def, c.support_tail_of_not_nil
    (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))] at hp
  have hs := c.length_support
  unfold cycleCheck
  simp only [← List.map_tail, List.length_map]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.1.isLt, y.2.isLt⟩
  · intro j _ hj hlast
    rw [List.length_tail] at hlast
    rw [pt_map hj, pt_map (by omega), coord_inj, ← c.getVert_eq_support_getElem (by omega),
      show j = c.length by omega]
    simp
  · intro j _ hj
    have hj' : j + 1 < c.support.length := by rw [List.length_tail] at hj; omega
    rw [pt_map (by omega), pt_map hj, near_coord, List.getElem_tail]
    exact List.isChain_iff_getElem.mp c.isChain_adj_support _ hj'
  · intro j _ hj k _ hk he
    rw [pt_map hj, pt_map hk, coord_inj] at he
    exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hp
      (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) he)

/-! ### The puzzle rules -/

private theorem unique_index_iff {α : Type} (f : α → Bool) (l : List α) :
    (∀ j, ∀ hj : j < l.length, ∀ k, ∀ hk : k < l.length,
      f l[j] → f l[k] → j = k) ↔ (l.filter f).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : f a = true
    · simp only [List.filter_cons_of_pos h, List.length_cons, Nat.succ_le_succ_iff,
        Nat.le_zero_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      constructor
      · intro e x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        intro hf
        exact Nat.succ_ne_zero _ (e (k + 1) (by omega) 0 (by omega) hf h)
      · intro no j hj k hk hj' hk'
        cases j with
        | succ j => exact (no _ (List.getElem_mem (n := j) (by omega)) hj').elim
        | zero =>
          cases k with
          | zero => rfl
          | succ k => exact (no _ (List.getElem_mem (n := k) (by omega)) hk').elim
    · rw [List.filter_cons_of_neg h, ← ih]
      constructor
      · intro e j hj k hk fj fk
        exact Nat.succ.inj (e _ (Nat.succ_lt_succ hj) _ (Nat.succ_lt_succ hk) fj fk)
      · intro e j hj k hk fj fk
        cases j with
        | zero => exact (h fj).elim
        | succ j =>
          cases k with
          | zero => exact (h fk).elim
          | succ k =>
            exact congrArg Nat.succ (e j (Nat.lt_of_succ_lt_succ hj) k
              (Nat.lt_of_succ_lt_succ hk) fj fk)

private theorem entry_iff (hu : covers i (cols i) U (c.support.map coord)) :
    entryCheck i U (c.support.map coord) ↔ ∀ k < i.1, (c.darts.filter fun d =>
      region i d.snd = k ∧ region i d.fst ≠ k).length ≤ 1 := by
  have hk : ∀ j < i.1, j ∈ U := fun _ hj => covers_mem hu (.inl hj)
  have hd : ∀ j < c.darts.length, j ∈ U := by
    intro j hj
    have hlt : j < c.length := by simpa using hj
    exact covers_mem hu (.inr (.inr (.inr (by simpa using hlt.le))))
  have len : (c.support.map coord).tail.length = c.darts.length := by simp
  simp only [entryCheck, len, every_iff hk, every_iff hd, ← unique_index_iff]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun l =>
    forall_congr' fun hl => ?_
  have he (n : ℕ) (hn : n < c.darts.length) : enters i.2 (c.support.map coord) k n ↔
      region i c.darts[n].snd = k ∧ region i c.darts[n].fst ≠ k := by
    have hlt : n < c.length := by simpa using hn
    unfold enters
    rw [← List.map_tail, pt_map (by simpa using hlt), pt_map (by simp; omega),
      lookup_coord, lookup_coord, SimpleGraph.Walk.snd_darts_getElem,
      SimpleGraph.Walk.fst_darts_getElem, List.getElem_dropLast]
  simp only [he j hj, he l hl, decide_eq_true_eq]

private theorem rules_iff (hu : covers i (cols i) U (c.support.map coord)) :
    regionCheck i (cols i) U (c.support.map coord) ∧ entryCheck i U (c.support.map coord) ↔
      Solves i c := by
  have hv (x : Cell i) : visited (c.support.map coord) (coord x) ↔ x ∈ c.support := by
    simp [visited, coord_inj]
  simp only [regionCheck, eachCell_iff hu, lookup_coord, near_coord, hv, entry_iff hu, Solves,
    forall_and, ne_eq]
  tauto

private theorem check_sound {w : ℕ} (h : check i (w, U, D, p)) :
    WellFormed i ∧ AllOrNothingFeasible i := by
  obtain ⟨hs, hu, hd, hc, hr, he⟩ := h
  have hw : w = cols i := width_eq hs
  subst w
  obtain ⟨u, c, hcyc, rfl⟩ := cycle_of_check hu hc
  exact ⟨wellFormed_of_rooted hs ((connectedCheck_iff hu).mp hd), u, c, hcyc,
    (rules_iff hu).mp ⟨hr, he⟩⟩

/-! ### Size and completeness -/

-- On a rectangular grid the number of cells is the sum of the decoded row lengths.
private theorem cells_le {x : Bits} (hx : bitDecode x = some i) (h : WellFormed i) :
    Fintype.card (Cell i) ≤ x.length := by
  have he : (i.2.map List.length).sum = rows i * cols i := by
    rw [List.map_congr_left (g := fun _ => cols i) h.2.2.1]
    simp [rows]
  obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hx
  have hs := sum_le_of_decode (α := List ℕ) List.length (fun _ _ e => decoded_list_length_le e) hb
  rw [he] at hs
  simp only [Cell, Fintype.card_prod, Fintype.card_fin, List.length_append]
  omega

private theorem regions_le (h : WellFormed i) : i.1 ≤ Fintype.card (Cell i) := by
  classical
  let r (k : Fin i.1) : Part i k.val := Classical.choice (h.2.2.2.2 k k.isLt).nonempty
  have inj : Function.Injective (fun k => (r k).val) := by
    intro a b he
    exact Fin.ext ((r a).property.symm.trans ((congrArg (region i) he).trans (r b).property))
  simpa using Fintype.card_le_of_injective _ inj

private theorem dimensions_le (h : WellFormed i) :
    rows i ≤ Fintype.card (Cell i) ∧ cols i ≤ Fintype.card (Cell i) := by
  simp only [Cell, Fintype.card_prod, Fintype.card_fin]
  exact ⟨Nat.le_mul_of_pos_right _ h.2.1, Nat.le_mul_of_pos_left _ h.1⟩

private theorem depth_length {N : ℕ} {d : Cell i → ℕ} (hr : rows i ≤ N) (hc : cols i ≤ N)
    (hd : ∀ x, d x < N) : (bitEncode (tableOf d)).length ≤ N * (2 * (N * (2 * N + 1)) + 1) := by
  apply le_trans (MaximumWeightConnectedSubgraph.length_encode_list_le (N * (2 * N + 1)) _ ?_)
  · apply Nat.mul_le_mul_right
    simpa [tableOf] using hr
  intro row hrow
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
  apply bounded_nat_list_encode_length_le _ _ (by simpa using hc)
  intro n hn
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
  exact hd _

private theorem path_length {N : ℕ} (hr : rows i ≤ N) (hc : cols i ≤ N)
    (hl : c.support.length ≤ N) :
    (bitEncode (c.support.map coord)).length ≤ N * (2 * (3 * N + 1) + 1) := by
  apply le_trans (MaximumWeightConnectedSubgraph.length_encode_list_le (3 * N + 1) _ ?_)
  · apply Nat.mul_le_mul_right
    simpa using hl
  intro a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  have hr' : x.1.val.size ≤ N := Nat.size_le.mpr
    ((x.1.isLt.trans_le hr).trans Nat.lt_two_pow_self)
  have hc' : x.2.val.size ≤ N := Nat.size_le.mpr
    ((x.2.isLt.trans_le hc).trans Nat.lt_two_pow_self)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  unfold coord
  dsimp only
  omega

private theorem pair_length (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem check_complete {x : Bits} (hx : bitDecode x = some i) (h : WellFormed i)
    (hf : AllOrNothingFeasible i) :
    ∃ t : Cert, (bitEncode t).length ≤ 40 * (x.length + 2) ^ 3 ∧ check i t := by
  obtain ⟨u, c, hc, hs⟩ := hf
  obtain ⟨d, hd, hbd⟩ := exists_depth h
  let N := x.length + 2
  have hcard := cells_le hx h
  have hr := (dimensions_le h).1.trans hcard
  have hw := (dimensions_le h).2.trans hcard
  have hk := (regions_le h).trans hcard
  have hl : c.length ≤ x.length := (hc.length_le_natCard.trans (by simpa using hcard))
  have hlen : c.support.length ≤ N := by rw [c.length_support]; unfold N; omega
  have hu : covers i (cols i) (List.range N) (c.support.map coord) := by
    refine ⟨⟨0, List.mem_range.mpr (by unfold N; omega), rfl⟩, fun n _ hn => ?_⟩
    rw [List.length_map, c.length_support] at hn
    change n < i.1 ∨ n < rows i ∨ n < cols i ∨ n < c.length + 1 at hn
    exact ⟨n + 1, List.mem_range.mpr (by unfold N; omega), rfl⟩
  refine ⟨(cols i, List.range N, tableOf d, c.support.map coord), ?_,
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, hu, (connectedCheck_iff hu).mpr hd, cycle_passes hc,
    (rules_iff hu).mpr hs⟩
  have hr' : rows i ≤ N := by unfold N; omega
  have hw' : cols i ≤ N := by unfold N; omega
  have hsize : (cols i).size ≤ N := Nat.size_le.mpr (hw'.trans_lt Nat.lt_two_pow_self)
  have hU := bounded_nat_list_encode_length_le (List.range N) N (by simp)
    (fun _ hmem => List.mem_range.mp hmem)
  have hD := depth_length (d := d) hr' hw' (fun x => (hbd x).trans_le
    (hcard.trans (by unfold N; omega)))
  have hP := path_length hr' hw' hlen
  simp only [pair_length, BinaryNatEncoding.length_bitEncode]
  unfold N at *
  nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2)]

/-! ### The verifier on raw bit strings -/

private def verify (r : Bits → Bool) (q : Bits × Bits) :=
  (bitDecode (α := AllOrNothingInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    r (delimit q.1 ++ q.2)

private theorem polyVerify {r : Bits → Bool} (hr : IsPolyTime r) : IsPolyTime (verify r) := by
  have ht := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyDecodable AllOrNothingInstance := polyDecodable_prod polyDecodable_nat ht
  have hc : PolyDecodable Cert := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod ht (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hr)
  refine polyFromRaw hp fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **ALL OR NOTHING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem allOrNothing_mem_NP :
    allOrNothingDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨r, hr, he⟩ := testsCheck
  refine ⟨Polynomial.C 40 * (Polynomial.X + Polynomial.C 2) ^ 3, verify r, polyVerify hr,
    fun x => ?_⟩
  cases hx : bitDecode (α := AllOrNothingInstance) x with
  | none => simp [allOrNothingDec, verify, hx]
  | some i =>
    simp only [allOrNothingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hf⟩
      obtain ⟨t, hl, hc⟩ := check_complete hx h hf
      refine ⟨bitEncode t, by simpa using hl, ?_⟩
      simpa [verify, hx] using (he _ _ (decode_pack hx (bitDecode_bitEncode t))).mpr hc
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hv.1.2
      exact check_sound ((he _ _ (decode_pack hx ht)).mp hv.2)

end MetaMathlibExt.Complexity.NPComplete.AllOrNothing
