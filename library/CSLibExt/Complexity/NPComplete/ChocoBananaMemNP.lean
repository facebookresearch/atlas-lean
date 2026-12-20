/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChocoBananaDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Interval.Set.Nat

/-!
# CHOCO BANANA belongs to NP

A certificate records a painting and the result of a flood fill. Each cell carries a component
label, a depth and a serial number within its component. Edges preserve the label, and among
cells with each label at most one lacks a neighbour of smaller depth with that label. Thus the
labels describe exactly the connected areas. For a clue `n` the serial numbers must give a
bijection onto `[0,n)`. This counts even nonrectangular areas without multiplying binary numbers.

An auxiliary downwards-closed list of indices supplies the bounded quantifiers. We check that it
covers the dimensions and each clue before relying on it. In particular, the verifier never
loops up to the value of an unchecked binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChocoBanana

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open SimpleGraph

private abbrev Cell (i : ChocoBananaInstance) := Fin (rows i) × Fin (cols i)

/-- Colour (zero for black), component label, depth, serial number. -/
private abbrev Mark := ℕ × ℕ × ℕ × ℕ

private abbrev Certificate := List ℕ × List (List Mark)

private def paint {i : ChocoBananaInstance} (m : Cell i → Mark) (p : Cell i) : Bool :=
  decide ((m p).1 = 0)

private def same {i : ChocoBananaInstance} (m : Cell i → Mark) (p q : Cell i) : Prop :=
  (m p).2.1 = (m q).2.1

private def descends {i : ChocoBananaInstance} (m : Cell i → Mark) (p : Cell i) : Prop :=
  ∃ q, (areaGraph (paint m)).Adj p q ∧ same m p q ∧ (m q).2.2.1 < (m p).2.2.1

private def fill {i : ChocoBananaInstance} (m : Cell i → Mark) : Prop :=
  ∀ p q, ((areaGraph (paint m)).Adj p q → same m p q) ∧
    (same m p q → p = q ∨ descends m p ∨ descends m q)

/-- Two distinct cells with a common label can be joined by descending from one of them. -/
private theorem reach_of_same {i : ChocoBananaInstance} {m : Cell i → Mark} (h : fill m)
    (p q : Cell i) (he : same m p q) : (areaGraph (paint m)).Reachable p q := by
  rcases (h p q).2 he with rfl | ⟨r, ha, hr, hd⟩ | ⟨r, ha, hr, hd⟩
  · exact Reachable.refl _
  · exact ha.reachable.trans (reach_of_same h r q (Eq.trans (Eq.symm hr) he))
  · exact (reach_of_same h p r (Eq.trans he hr)).trans ha.symm.reachable
termination_by (m p).2.2.1 + (m q).2.2.1

private theorem area_eq {i : ChocoBananaInstance} {m : Cell i → Mark} (h : fill m)
    (p : Cell i) : area (paint m) p = {q | same m p q} := by
  ext q
  change (areaGraph (paint m)).connectedComponentMk q = _ ↔ same m p q
  rw [eq_comm, ConnectedComponent.eq]
  refine ⟨?_, reach_of_same h p q⟩
  rintro ⟨w⟩
  induction w with
  | nil => exact Eq.refl _
  | @cons a b c hab w ih => exact Eq.trans ((h a b).1 hab) ih

private def rectangle {i : ChocoBananaInstance} (m : Cell i → Mark) (p : Cell i) : Prop :=
  ∃ a b : Cell i, a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧
    ∀ q, same m p q ↔ a.1 ≤ q.1 ∧ q.1 ≤ b.1 ∧ a.2 ≤ q.2 ∧ q.2 ≤ b.2

private theorem rectangle_iff {i : ChocoBananaInstance} {m : Cell i → Mark} (h : fill m)
    (p : Cell i) : rectangle m p ↔ IsRectangle (area (paint m) p) := by
  rw [area_eq h]
  constructor
  · rintro ⟨a, b, hr, hc, he⟩
    exact ⟨a.1, b.1, a.2, b.2, hr, hc, Set.ext he⟩
  · rintro ⟨r, s, c, d, hr, hc, he⟩
    exact ⟨(r, c), (s, d), hr, hc, fun q => Set.ext_iff.mp he q⟩

private def numbered {i : ChocoBananaInstance} (ns : List ℕ) (m : Cell i → Mark)
    (p : Cell i) (n : ℕ) : Prop :=
  n ∈ ns ∧ (∀ q, same m p q → (m q).2.2.2 < n) ∧
    (∀ q r, same m p q → same m p r → (m q).2.2.2 = (m r).2.2.2 → q = r) ∧
    ∀ k ∈ ns, k < n → ∃ q, same m p q ∧ (m q).2.2.2 = k

private def closed (ns : List ℕ) : Prop :=
  ∀ k ∈ ns, k = 0 ∨ ∃ j ∈ ns, j + 1 = k

private theorem closed.down {ns : List ℕ} (h : closed ns) {n : ℕ} (hn : n ∈ ns)
    {k : ℕ} (hk : k ≤ n) : k ∈ ns := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hk] using hn
  | succ n ih =>
    rcases h _ hn with he | ⟨j, hj, he⟩
    · omega
    have : j = n := Nat.succ.inj he
    subst j
    rcases hk.eq_or_lt with rfl | hlt
    · exact hn
    · exact ih hj (by omega)

private def valid {i : ChocoBananaInstance} (ns : List ℕ) (m : Cell i → Mark) : Prop :=
  fill m ∧ ∀ p, (paint m p = true ↔ rectangle m p) ∧
    (clue i p ≠ 0 → numbered ns m p (clue i p))

private theorem sound {i : ChocoBananaInstance} {ns : List ℕ} {m : Cell i → Mark}
    (hc : closed ns) (h : valid ns m) : ChocoBananaFeasible i := by
  have e (p) := (h.2 p).1.trans (rectangle_iff h.1 p)
  refine ⟨paint m, fun p => (e p).mp, fun p hw hr => ?_, fun p hn => ?_⟩
  · exact Bool.false_ne_true (hw.symm.trans ((e p).mpr hr))
  · obtain ⟨hm, hl, hi, hs⟩ := (h.2 p).2 hn
    rw [area_eq h.1]
    have hb : Set.BijOn (fun q => (m q).2.2.2) {q | same m p q} (Set.Iio (clue i p)) :=
      ⟨fun q => hl q, fun q hq r hr => hi q r hq hr,
        fun k hk => hs k (hc.down hm (le_of_lt hk)) hk⟩
    simpa using hb.ncard_eq


/-! ### Producing the flood fill and numbering -/

private theorem nearer {V : Type} {G : SimpleGraph V} {p r : V} (h : G.Reachable p r)
    (hne : p ≠ r) : ∃ q, G.Adj p q ∧ G.dist q r < G.dist p r := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ q _ ha w =>
    refine ⟨q, ha, ?_⟩
    rw [← hw, Walk.length_cons]
    exact Nat.lt_succ_of_le (dist_le w)

private theorem numbering {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, ∀ c : G.ConnectedComponent, Set.BijOn f c.supp (Set.Iio c.supp.ncard) := by
  classical
  let _ := Fintype.ofFinite V
  let e (c : G.ConnectedComponent) : c.supp ≃ Fin c.supp.ncard :=
    Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard _)
  let f (p : V) := (e (G.connectedComponentMk p) ⟨p, rfl⟩).val
  have hf (c : G.ConnectedComponent) (p : V) (hp : p ∈ c.supp) :
      f p = (e c ⟨p, hp⟩).val := by
    change G.connectedComponentMk p = c at hp
    subst c
    rfl
  refine ⟨f, fun c => ⟨fun p hp => ?_, fun p hp q hq he => ?_, fun k hk => ?_⟩⟩
  · rw [hf c p hp]
    exact (e c ⟨p, hp⟩).isLt
  · rw [hf c p hp, hf c q hq] at he
    exact congrArg Subtype.val ((e c).injective (Fin.ext he))
  · obtain ⟨⟨p, hp⟩, he⟩ := (e c).surjective ⟨k, hk⟩
    exact ⟨p, hp, (hf c p hp).trans (congrArg Fin.val he)⟩

private def small (N : ℕ) (e : Mark) : Prop :=
  e.1 ≤ N ∧ e.2.1 ≤ N ∧ e.2.2.1 ≤ N ∧ e.2.2.2 ≤ N

private theorem complete {i : ChocoBananaInstance} (hf : ChocoBananaFeasible i) (N : ℕ)
    (hn : Fintype.card (Cell i) ≤ N) (hpos : 0 < N) :
    ∃ m : Cell i → Mark, valid (List.range (N + 1)) m ∧ ∀ p, small N (m p) := by
  classical
  obtain ⟨b, hb, hw, hnum⟩ := hf
  let G := areaGraph b
  let C := G.connectedComponentMk
  let root (p : Cell i) := (C p).out
  let code (p : Cell i) := (Fintype.equivFin (Cell i) (root p)).val
  obtain ⟨f, hbij⟩ := numbering G
  let m (p : Cell i) : Mark := (if b p then 0 else 1, code p, G.dist p (root p), f p)
  have hp : paint m = b := by
    funext p
    simp [paint, m]
  have hs (p q) : same m p q ↔ C p = C q := by
    change code p = code q ↔ _
    refine ⟨fun h => ?_, fun h => by simp only [code, root, h]⟩
    have he : root p = root q := (Fintype.equivFin _).injective (Fin.ext h)
    exact (C p).out_eq.symm.trans ((congrArg C he).trans (C q).out_eq)
  have hr (p) : G.Reachable p (root p) := ConnectedComponent.exact (C p).out_eq.symm
  have hd (p) (hne : p ≠ root p) : descends m p := by
    obtain ⟨q, ha, hl⟩ := nearer (hr p) hne
    have he : C p = C q := ConnectedComponent.sound ha.reachable
    refine ⟨q, by rw [hp]; exact ha, (hs p q).mpr he, ?_⟩
    change G.dist q (root q) < G.dist p (root p)
    rwa [show root q = root p by simp only [root, he]]
  have hfill : fill m := by
    intro p q
    rw [hp]
    refine ⟨fun h => (hs p q).mpr (ConnectedComponent.sound h.reachable), fun h => ?_⟩
    by_cases h₁ : p = root p
    · by_cases h₂ : q = root q
      · exact Or.inl (h₁.trans ((congrArg Quot.out ((hs p q).mp h)).trans h₂.symm))
      · exact Or.inr (Or.inr (hd q h₂))
    · exact Or.inr (Or.inl (hd p h₁))
  have hbound (c : G.ConnectedComponent) : c.supp.ncard ≤ N :=
    c.supp.ncard_le_card.trans (by simpa only [Nat.card_eq_fintype_card] using hn)
  refine ⟨m, ⟨hfill, fun p => ⟨?_, fun h => ?_⟩⟩, fun p => ?_⟩
  · rw [rectangle_iff hfill, hp]
    refine ⟨hb p, fun hr' => ?_⟩
    cases he : b p with
    | true => rfl
    | false => exact (hw p he hr').elim
  · have he : (C p).supp.ncard = clue i p := hnum p h
    have hm (q) : same m p q ↔ q ∈ (C p).supp := (hs p q).trans eq_comm
    have hf := hbij (C p)
    rw [he] at hf
    refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le (he ▸ hbound (C p))),
      fun q hq => hf.1 ((hm q).mp hq), fun q r hq hr' => hf.2.1 ((hm q).mp hq) ((hm r).mp hr'),
      fun k _ hk => ?_⟩
    obtain ⟨q, hq, heq⟩ := hf.2.2 hk
    exact ⟨q, (hm q).mpr hq, heq⟩
  · obtain ⟨w, hw', he⟩ := (hr p).exists_path_of_dist
    have hl : w.length < Fintype.card (Cell i) := hw'.length_lt
    have hfp : f p < (C p).supp.ncard := (hbij (C p)).1 (show p ∈ (C p).supp from rfl)
    exact ⟨by change (if b p then 0 else 1) ≤ N; split <;> omega,
      le_trans (Fin.isLt _).le hn, le_trans (he.ge.trans hl.le) hn, hfp.le.trans (hbound _)⟩


/-! ### Polynomial-time tests with bound variables

`D g s` relates the values `g` of the free variables to a raw input `s`. The maps witnessing
`Reads` and `Checks` run in polynomial time on *all* strings. Their specifications are required
only on related inputs. Binding a variable packs the old context before its raw frame payload.
-/

private abbrev Bits := List Bool

private def Reads {Γ α : Type} [BitstringEncoding α] (D : Γ → Bits → Prop) (f : Γ → α) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ g s, D g s → bitDecode (r s) = some (f g)

private def Checks {Γ : Type} (D : Γ → Bits → Prop) (P : Γ → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ g s, D g s → (r s = true ↔ P g)

private def extend {Γ : Type} (D : Γ → Bits → Prop) (α : Type) [BitstringEncoding α]
    (p : Γ × α) (s : Bits) : Prop :=
  D p.1 (firstFrame s) ∧ bitDecode (afterFrame s) = some p.2

section Tests

variable {Γ α β : Type} [BitstringEncoding α] [BitstringEncoding β] {D : Γ → Bits → Prop}
  {P Q : Γ → Prop} {f : Γ → α} {u v : Γ → ℕ} {l : Γ → List α}

private theorem Reads.up (h : Reads D f) : Reads (extend D β) (fun p => f p.1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun p s hs => he _ _ hs.1⟩

private theorem boundVar : Reads (extend D α) Prod.snd :=
  ⟨_, polyAfterFrame, fun _ _ h => h.2⟩

private theorem Reads.fst {a : Γ → α × β} (h : Reads D a) : Reads D (fun g => (a g).1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun g s hs => (decode_pair_fields (he g s hs)).1⟩

private theorem Reads.snd {a : Γ → α × β} (h : Reads D a) : Reads D (fun g => (a g).2) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun g s hs => (decode_pair_fields (he g s hs)).2⟩

private theorem literal (a : α) : Reads D (fun _ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.nat (h : Reads D u) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ g s, D g s → decodeNat (r s) = u g := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨r, hr, fun g s hs => Option.some.inj (he g s hs)⟩

private theorem Reads.get (hl : Reads D l) (hu : Reads D u) (d : α) :
    Reads D (fun g => (l g).getD (u g) d) := by
  obtain ⟨r, hr, he⟩ := hl
  obtain ⟨a, ha, ea⟩ := hu.nat
  refine ⟨_, polyIte (polyFrameLt ha hr) (polyFrameAt ha hr) (polyConst (bitEncode d)), ?_⟩
  intro g s hs
  dsimp only
  rw [← ea g s hs, frameLt_decode (he g s hs)]
  by_cases h : decodeNat (a s) < (l g).length
  · simp only [h, decide_true, ite_true, List.getD_eq_getElem _ _ h]
    exact frameAt_decode (he g s hs) h
  · simp [h, List.getD]

private theorem Reads.ltLen (hu : Reads D u) (hl : Reads D l) :
    Checks D (fun g => u g < (l g).length) := by
  obtain ⟨r, hr, he⟩ := hl
  obtain ⟨a, ha, ea⟩ := hu.nat
  refine ⟨_, polyFrameLt ha hr, fun g s hs => ?_⟩
  rw [frameLt_decode (he g s hs), ea g s hs, decide_eq_true_eq]

private theorem Reads.lenEq (hl : Reads D l) (hu : Reads D u) :
    Checks D (fun g => (l g).length = u g) := by
  obtain ⟨r, hr, he⟩ := hl
  obtain ⟨a, ha, ea⟩ := hu.nat
  refine ⟨_, polyFrameCountEq ha hr, fun g s hs => ?_⟩
  rw [frameCountEq_decode (he g s hs), ea g s hs, decide_eq_true_eq]

private theorem Reads.eq (hu : Reads D u) (hv : Reads D v) : Checks D (fun g => u g = v g) := by
  obtain ⟨a, ha, ea⟩ := hu.nat
  obtain ⟨b, hb, eb⟩ := hv.nat
  refine ⟨_, polyNatEq ha hb, fun g s hs => ?_⟩
  rw [ea g s hs, eb g s hs, decide_eq_true_eq]

private theorem Reads.lt (hu : Reads D u) (hv : Reads D v) : Checks D (fun g => u g < v g) := by
  obtain ⟨a, ha, ea⟩ := hu.nat
  obtain ⟨b, hb, eb⟩ := hv.nat
  refine ⟨_, polyNatLt ha hb, fun g s hs => ?_⟩
  rw [ea g s hs, eb g s hs, decide_eq_true_eq]

private theorem Reads.next (hu : Reads D u) (hv : Reads D v) :
    Checks D (fun g => u g + 1 = v g) := by
  obtain ⟨a, ha, ea⟩ := hu.nat
  obtain ⟨b, hb, eb⟩ := hv.nat
  refine ⟨_, ResourceConstrainedScheduling.polyAddEq ha (polyConst (encodeNat 1)) hb,
    fun g s hs => ?_⟩
  rw [ea g s hs, eb g s hs, decode_encodeNat, decide_eq_true_eq]

private theorem Checks.congr (h : Checks D P) (he : ∀ g, P g ↔ Q g) : Checks D Q :=
  (show P = Q from funext fun g => propext (he g)) ▸ h

private theorem Checks.and (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g ∧ Q g) := by
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨a, ha, ea⟩ := h'
  refine ⟨_, combine Bool.and hr ha, fun g s hs => ?_⟩
  rw [Bool.and_eq_true, he g s hs, ea g s hs]

private theorem Checks.not (h : Checks D P) : Checks D (fun g => ¬ P g) := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨_, polyNotB hr, fun g s hs => ?_⟩
  simp [← he g s hs]

private theorem Checks.or (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g ∨ Q g) :=
  (h.not.and h'.not).not.congr fun _ => by tauto

private theorem Checks.imp (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g → Q g) :=
  (h.not.or h').congr fun _ => by tauto

private theorem Checks.iff (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g ↔ Q g) :=
  ((h.imp h').and (h'.imp h)).congr fun _ => by tauto

private theorem Reads.le (hu : Reads D u) (hv : Reads D v) : Checks D (fun g => u g ≤ v g) :=
  (hv.lt hu).not.congr fun _ => not_lt

private theorem Checks.all {R : Γ → α → Prop} (hl : Reads D l)
    (h : Checks (extend D α) (fun p => R p.1 p.2)) : Checks D (fun g => ∀ a ∈ l g, R g a) := by
  classical
  obtain ⟨r, hr, he⟩ := hl
  obtain ⟨a, ha, ea⟩ := h
  let test (s t : Bits) := a (delimit s ++ t)
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp ha) hid hr,
    fun g s hs => ?_⟩
  have hh (t : Bits) (x : α) (hx : bitDecode t = some x) : test s t = decide (R g x) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ea (g, x) _ (by simp [extend, hs, hx])
  rw [allF_decode (he g s hs) hh]
  simp

private theorem Checks.ex {R : Γ → α → Prop} (hl : Reads D l)
    (h : Checks (extend D α) (fun p => R p.1 p.2)) : Checks D (fun g => ∃ a ∈ l g, R g a) :=
  (Checks.all (R := fun g a => ¬ R g a) hl h.not).not.congr fun _ => by simp

private theorem Reads.mem {ns : Γ → List ℕ} (hu : Reads D u) (hl : Reads D ns) :
    Checks D (fun g => u g ∈ ns g) :=
  (Checks.ex (R := fun g a => u g = a) hl (hu.up.eq boundVar)).congr fun _ => by simp

end Tests

/-! ### Checking the input and quantifying over the grid -/

private abbrev Board := ChocoBananaInstance × Certificate

private def ready (b : Board) : Prop :=
  WellFormed b.1 ∧ closed b.2.1 ∧ rows b.1 ∈ b.2.1 ∧ cols b.1 ∈ b.2.1

private def marks (b : Board) (p : Cell b.1) : Mark :=
  (b.2.2.getD p.1 []).getD p.2 (0, 0, 0, 0)

private def withCell {Γ : Type} (D : Γ → Bits → Prop) (b : Γ → Board)
    (p : Σ g, Cell (b g).1) (s : Bits) : Prop :=
  extend (extend D ℕ) ℕ ((p.1, p.2.1.val), p.2.2.val) s

private structure GridRead {Γ : Type} (D : Γ → Bits → Prop) (b : Γ → Board) : Prop where
  read : Reads D b
  ok : ∀ g s, D g s → ready (b g)

private structure Point {Γ : Type} (D : Γ → Bits → Prop) {b : Γ → Board}
    (p : ∀ g, Cell (b g).1) : Prop where
  row : Reads D (fun g => (p g).1.val)
  col : Reads D (fun g => (p g).2.val)

section GridTests

variable {Γ : Type} {D : Γ → Bits → Prop} {b : Γ → Board}
  {p q : ∀ g, Cell (b g).1}

private theorem topRow (h : Reads D b) : Reads D (fun g => (b g).1.headD []) := by
  have he (i : ChocoBananaInstance) : i.headD [] = i.getD 0 [] := by cases i <;> rfl
  simp only [he]
  exact h.fst.get (literal 0) []

private theorem checksReady (h : Reads D b) : Checks D (fun g => ready (b g)) := by
  have hi := h.fst
  have ht := topRow h
  have hn := h.snd.fst
  have hc : Checks D (fun g => closed (b g).2.1) := by
    unfold closed
    apply Checks.all hn
    refine Checks.or (boundVar.eq (literal 0)) ?_
    apply Checks.ex hn.up
    exact boundVar.next boundVar.up
  -- Use the same width witness for the first row and for every row.
  have hw : Checks D (fun g => ∃ n ∈ (b g).2.1, ((b g).1.headD []).length = n ∧
      ∀ row ∈ (b g).1, row.length = n) := by
    apply Checks.ex hn
    refine (ht.up.lenEq boundVar).and ?_
    apply Checks.all hi.up
    exact boundVar.lenEq boundVar.up
  have hr : Checks D (fun g => ∃ n ∈ (b g).2.1, (b g).1.length = n) := by
    apply Checks.ex hn
    exact hi.up.lenEq boundVar
  refine (((literal 0).ltLen hi).and (((literal 0).ltLen ht).and (hc.and (hr.and hw)))).congr
    fun g => ?_
  simp only [ready, WellFormed, rows, cols]
  grind

private theorem Reads.liftCell {α : Type} [BitstringEncoding α] {f : Γ → α} (h : Reads D f)
    (b : Γ → Board) : Reads (withCell D b) (fun p => f p.1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, (polyFirstFrame.comp polyFirstFrame).comp hr, fun p s hs => he _ _ hs.1.1⟩

private theorem GridRead.more (h : GridRead D b) :
    GridRead (withCell D b) (fun p => b p.1) :=
  ⟨h.read.liftCell b, fun _ _ hs => h.ok _ _ hs.1.1⟩

private theorem Point.more (h : Point (b := b) D p) :
    Point (b := fun x => b x.1) (withCell D b) (fun x => p x.1) :=
  ⟨h.row.liftCell b, h.col.liftCell b⟩

private theorem here : Point (b := fun x => b x.1) (withCell D b) (fun x => x.2) :=
  ⟨⟨_, polyFirstFrame.comp polyAfterFrame, fun _ _ hs => hs.1.2⟩,
    ⟨_, polyAfterFrame, fun _ _ hs => hs.2⟩⟩

private theorem GridRead.allCells (h : GridRead D b) {P : ∀ g, Cell (b g).1 → Prop}
    (hp : Checks (withCell D b) (fun x => P x.1 x.2)) : Checks D (fun g => ∀ p, P g p) := by
  obtain ⟨r, hr, he⟩ := hp
  let R (g : Γ) (j k : ℕ) := ∀ (hj : j < rows (b g).1) (hk : k < cols (b g).1),
    P g (⟨j, hj⟩, ⟨k, hk⟩)
  have ht : Checks D (fun g => ∀ j ∈ (b g).2.1, ∀ k ∈ (b g).2.1, R g j k) := by
    apply Checks.all h.read.snd.fst
    apply Checks.all h.read.snd.fst.up
    have hrow : Checks (extend (extend D ℕ) ℕ) (fun x => x.1.2 < rows (b x.1.1).1) :=
      boundVar.up.ltLen h.read.fst.up.up
    have hcol : Checks (extend (extend D ℕ) ℕ) (fun x => x.2 < cols (b x.1.1).1) :=
      boundVar.ltLen (topRow h.read).up.up
    obtain ⟨a, ha, ea⟩ := (hrow.and hcol).not
    refine ⟨_, combine Bool.or ha hr, ?_⟩
    rintro ⟨⟨g, j⟩, k⟩ s hs
    rw [Bool.or_eq_true, ea _ _ hs]
    by_cases hj : j < rows (b g).1
    · by_cases hk : k < cols (b g).1
      · have hh := he ⟨g, (⟨j, hj⟩, ⟨k, hk⟩)⟩ s hs
        simp [R, hj, hk, hh]
      · simp [R, hk]
    · simp [R, hj]
  obtain ⟨a, ha, ea⟩ := ht
  refine ⟨a, ha, fun g s hs => (ea g s hs).trans ?_⟩
  obtain ⟨-, hc, hr', hw⟩ := h.ok g s hs
  exact ⟨fun ht p => ht _ (hc.down hr' p.1.isLt.le) _ (hc.down hw p.2.isLt.le)
    p.1.isLt p.2.isLt, fun ht _ _ _ _ _ _ => ht _⟩

private theorem GridRead.someCell (h : GridRead D b) {P : ∀ g, Cell (b g).1 → Prop}
    (hp : Checks (withCell D b) (fun x => P x.1 x.2)) : Checks D (fun g => ∃ p, P g p) :=
  (h.allCells (P := fun g p => ¬ P g p) hp.not).not.congr fun _ => by simp

private theorem GridRead.mark (h : GridRead D b) (hp : Point (b := b) D p) :
    Reads D (fun g => marks (b g) (p g)) :=
  (h.read.snd.snd.get hp.row []).get hp.col (0, 0, 0, 0)

private theorem GridRead.label (h : GridRead D b) (hp : Point (b := b) D p)
    (hq : Point (b := b) D q) : Checks D (fun g => same (marks (b g)) (p g) (q g)) :=
  (h.mark hp).snd.fst.eq (h.mark hq).snd.fst

private theorem GridRead.black (h : GridRead D b) (hp : Point (b := b) D p) :
    Checks D (fun g => paint (marks (b g)) (p g) = true) :=
  ((h.mark hp).fst.eq (literal 0)).congr fun _ => decide_eq_true_iff.symm

private theorem Point.eq (hp : Point (b := b) D p) (hq : Point (b := b) D q) :
    Checks D (fun g => p g = q g) :=
  ((hp.row.eq hq.row).and (hp.col.eq hq.col)).congr fun _ => by
    simp only [Prod.ext_iff, Fin.ext_iff]

private theorem GridRead.adj (h : GridRead D b) (hp : Point (b := b) D p)
    (hq : Point (b := b) D q) :
    Checks D (fun g => (areaGraph (paint (marks (b g)))).Adj (p g) (q g)) := by
  have hr := (hp.row.next hq.row).or (hq.row.next hp.row)
  have hc := (hp.col.next hq.col).or (hq.col.next hp.col)
  have hg := (hr.and (hp.col.eq hq.col)).or (hc.and (hp.row.eq hq.row))
  refine (hg.and ((hp.eq hq).not.and ((h.black hp).iff (h.black hq)))).congr fun g => ?_
  simp only [areaGraph, grid, inf_adj, boxProd_adj, pathGraph_adj, fromRel_adj, Fin.ext_iff]
  rw [← Bool.eq_iff_iff]
  grind

private theorem GridRead.parent (h : GridRead D b) (hp : Point (b := b) D p) :
    Checks D (fun g => descends (marks (b g)) (p g)) := by
  unfold descends
  apply h.someCell
  exact (h.more.adj hp.more here).and ((h.more.label hp.more here).and
    ((h.more.mark here).snd.snd.fst.lt (h.more.mark hp.more).snd.snd.fst))

private theorem GridRead.flood (h : GridRead D b) : Checks D (fun g => fill (marks (b g))) := by
  unfold fill
  apply h.allCells
  apply h.more.allCells
  have h₁ := h.more.more
  have he := h₁.label here.more here
  exact ((h₁.adj here.more here).imp he).and (he.imp ((here.more.eq here).or
    ((h₁.parent here.more).or (h₁.parent here))))

private theorem GridRead.box (h : GridRead D b) (hp : Point (b := b) D p) :
    Checks D (fun g => rectangle (marks (b g)) (p g)) := by
  unfold rectangle
  apply h.someCell
  apply h.more.someCell
  have hb := h.more.more
  refine Checks.and ?_ (Checks.and ?_ ?_)
  · exact here.more.row.le here.row
  · exact here.more.col.le here.col
  apply hb.allCells
  refine (hb.more.label hp.more.more.more here).iff ?_
  exact (here.more.more.row.le here.row).and ((here.row.le here.more.row).and
    ((here.more.more.col.le here.col).and (here.col.le here.more.col)))

private theorem GridRead.count (h : GridRead D b) (hp : Point (b := b) D p)
    {n : Γ → ℕ} (hn : Reads D n) :
    Checks D (fun g => numbered (b g).2.1 (marks (b g)) (p g) (n g)) := by
  unfold numbered
  refine (hn.mem h.read.snd.fst).and (Checks.and ?_ (Checks.and ?_ ?_))
  · apply h.allCells
    exact (h.more.label hp.more here).imp ((h.more.mark here).snd.snd.snd.lt (hn.liftCell b))
  · apply h.allCells
    apply h.more.allCells
    have h₂ := h.more.more
    exact (h₂.label hp.more.more here.more).imp ((h₂.label hp.more.more here).imp
      (((h₂.mark here.more).snd.snd.snd.eq (h₂.mark here).snd.snd.snd).imp (here.more.eq here)))
  · apply Checks.all h.read.snd.fst
    refine (boundVar.lt hn.up).imp ?_
    have hg : GridRead (extend D ℕ) (fun x => b x.1) :=
      ⟨h.read.up, fun _ _ hs => h.ok _ _ hs.1⟩
    have hq : Point (b := fun x => b x.1) (extend D ℕ) (fun x => p x.1) := ⟨hp.row.up, hp.col.up⟩
    apply hg.someCell
    exact (hg.more.label hq.more here).and
      ((hg.more.mark here).snd.snd.snd.eq (boundVar.liftCell _))

private theorem GridRead.rules (h : GridRead D b) :
    Checks D (fun g => valid (b g).2.1 (marks (b g))) := by
  unfold valid
  refine h.flood.and ?_
  apply h.allCells
  have hn : Reads (withCell D b) (fun x => clue (b x.1).1 x.2) :=
    (h.more.read.fst.get here.row []).get here.col 0
  exact ((h.more.black here).iff (h.more.box here)).and
    ((hn.eq (literal 0)).not.imp (h.more.count here hn))

end GridTests

private def accepts (b : Board) : Prop := ready b ∧ valid b.2.1 (marks b)

private theorem checksAccepts : Checks (fun b s => bitDecode s = some b) accepts := by
  let D (b : Board) (s : Bits) := bitDecode s = some b
  have h : Reads D id := ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ hs => hs⟩
  have hg : GridRead (fun b s => D b s ∧ ready b) id :=
    ⟨⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ hs => hs.1⟩, fun _ _ hs => hs.2⟩
  obtain ⟨a, ha, ea⟩ := checksReady h
  obtain ⟨r, hr, er⟩ := hg.rules
  refine ⟨_, combine Bool.and ha hr, fun b s hs => ?_⟩
  rw [Bool.and_eq_true, ea b s hs]
  exact and_congr_right fun hb => er b s ⟨hs, hb⟩

/-! ### A short certificate on each yes-instance -/

open Cslib.Complexity.PolynomialEncoding (decoded_list_length_le bounded_nat_list_encode_length_le)
open MaximumLeafSpanningTree (length_encode_list_le)

private def table {i : ChocoBananaInstance} (m : Cell i → Mark) : List (List Mark) :=
  List.ofFn fun r : Fin (rows i) => List.ofFn fun c : Fin (cols i) => m (r, c)

private theorem marks_table {i : ChocoBananaInstance} (ns : List ℕ) (m : Cell i → Mark) :
    marks (i, ns, table m) = m := by
  funext p
  have hr : p.1.val < (table m).length := by simp [table]
  have hc : p.2.val < (List.ofFn fun c : Fin (cols i) => m (p.1, c)).length := by simp
  simp only [marks, List.getD_eq_getElem _ _ hr]
  simp only [table, List.getElem_ofFn, Fin.eta, List.getD_eq_getElem _ _ hc, Prod.mk.eta]

private theorem mark_length {N : ℕ} {e : Mark} (he : small N e) :
    (bitEncode e).length ≤ 7 * N + 3 := by
  have hs (a : ℕ) (ha : a ≤ N) : a.size ≤ N := Nat.size_le.mpr (ha.trans_lt Nat.lt_two_pow_self)
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨ha, hb, hc, hd⟩ := he
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++
    (delimit (bitEncode c) ++ bitEncode d))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hs a ha
  have := hs b hb
  have := hs c hc
  have := hs d hd
  omega

private theorem cert_length {i : ChocoBananaInstance} {N : ℕ} {m : Cell i → Mark}
    (hr : rows i ≤ N) (hc : cols i ≤ N) (hm : ∀ p, small N (m p)) :
    (bitEncode (List.range (N + 1), table m)).length ≤ 64 * (N + 1) ^ 3 := by
  have hl := bounded_nat_list_encode_length_le (List.range (N + 1)) (N + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have ht : (bitEncode (table m)).length ≤ N * (2 * (N * (2 * (7 * N + 3) + 1)) + 1) := by
    refine (length_encode_list_le (table m) (B := N * (2 * (7 * N + 3) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [table] using hr))
    intro row hrow
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
    refine (length_encode_list_le _ (B := 7 * N + 3) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hc))
    intro e he
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
    exact mark_length (hm (r, c))
  change (delimit (bitEncode (List.range (N + 1))) ++ bitEncode (table m)).length ≤ _
  rw [List.length_append, length_delimit]
  ring_nf at hl ht ⊢
  omega

private theorem short {x : Bits} {i : ChocoBananaInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : ChocoBananaFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 ∧ accepts (i, c) := by
  have hr : rows i ≤ x.length := decoded_list_length_le hx
  have ht := sum_le_of_decode (List.length (α := ℕ)) (fun _ _ h => decoded_list_length_le h) hx
  have hm : i.map List.length = List.replicate i.length (cols i) := by
    rw [List.eq_replicate_iff]
    exact ⟨List.length_map _, fun a ha => by
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha
      exact hw.2.2 r hr'⟩
  rw [hm, List.sum_replicate, smul_eq_mul] at ht
  have hc : cols i ≤ x.length := (Nat.le_mul_of_pos_left _ hw.1).trans ht
  have hn : Fintype.card (Cell i) ≤ x.length := by
    simpa only [Cell, Fintype.card_prod, Fintype.card_fin, rows] using ht
  obtain ⟨m, hv, hs⟩ := complete hf x.length hn (hw.1.trans_le hr)
  refine ⟨(List.range (x.length + 1), table m), cert_length hr hc hs,
    ⟨hw, ?_, List.mem_range.mpr (Nat.lt_succ_of_le hr), List.mem_range.mpr (Nat.lt_succ_of_le hc)⟩,
    ?_⟩
  · intro k hk
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hk)), rfl⟩
  · rw [marks_table]
    exact hv

/-! ### Verifying the actual bit strings -/

private def verify (r : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := ChocoBananaInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && r (delimit q.1 ++ q.2)

private theorem polyVerify {r : Bits → Bool} (hr : IsPolyTime r) : IsPolyTime (verify r) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hi : PolyDecodable ChocoBananaInstance := polyDecodable_list (polyDecodable_list hn)
  have hm : PolyDecodable Mark :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list (polyDecodable_list hm))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hr)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

private theorem decodeBoard {x w : Bits} {i : ChocoBananaInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    bitDecode (α := Board) (delimit x ++ w) = some (i, c) := by
  have h : (bitDecode (α := Board) (delimit x ++ w)).isSome = true := by
    simp [decode_pair_isSome, undelimit_delimit, hx, hw]
  obtain ⟨⟨a, b⟩, he⟩ := Option.isSome_iff_exists.mp h
  have hp := decode_pair_fields he
  simp only [firstFrame_delimit, afterFrame_delimit, hx, hw, Option.some.injEq] at hp
  rwa [hp.1, hp.2]

/-- **CHOCO BANANA belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chocoBanana_mem_NP :
    chocoBananaDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨r, hr, he⟩ := checksAccepts
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify r, polyVerify hr, fun x => ?_⟩
  cases hx : bitDecode (α := ChocoBananaInstance) x with
  | none => simp [chocoBananaDec, verify, hx]
  | some i =>
    simp only [chocoBananaDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, ha⟩ := short hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      have hv := (he _ _ (decodeBoard hx (bitDecode_bitEncode c))).mpr ha
      simp [verify, hx, hv]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨⟨hi, hc, -⟩, ha⟩ := (he _ _ (decodeBoard hx hw)).mp hv
        exact ⟨hi, sound hc ha⟩

end MetaMathlibExt.Complexity.NPComplete.ChocoBanana
