/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChocoBananaDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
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

public abbrev Bits := List Bool

@[expose]
public def Reads {Γ α : Type} [BitstringEncoding α] (D : Γ → Bits → Prop) (f : Γ → α) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ g s, D g s → bitDecode (r s) = some (f g)

@[expose] public def Checks {Γ : Type} (D : Γ → Bits → Prop) (P : Γ → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ g s, D g s → (r s = true ↔ P g)

public def extend {Γ : Type} (D : Γ → Bits → Prop) (α : Type) [BitstringEncoding α]
    (p : Γ × α) (s : Bits) : Prop :=
  D p.1 (firstFrame s) ∧ bitDecode (afterFrame s) = some p.2

section Tests

variable {Γ α β : Type} [BitstringEncoding α] [BitstringEncoding β] {D : Γ → Bits → Prop}
  {P Q : Γ → Prop} {f : Γ → α} {u v : Γ → ℕ} {l : Γ → List α}

public theorem Reads.up (h : Reads D f) : Reads (extend D β) (fun p => f p.1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun p s hs => he _ _ hs.1⟩

public theorem boundVar : Reads (extend D α) Prod.snd :=
  ⟨_, polyAfterFrame, fun _ _ h => h.2⟩

public theorem Reads.fst {a : Γ → α × β} (h : Reads D a) : Reads D (fun g => (a g).1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun g s hs => (decode_pair_fields (he g s hs)).1⟩

public theorem Reads.snd {a : Γ → α × β} (h : Reads D a) : Reads D (fun g => (a g).2) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun g s hs => (decode_pair_fields (he g s hs)).2⟩

public theorem literal (a : α) : Reads D (fun _ => a) :=
  ⟨_, (PolyRaw.const (bitEncode a)).isPolyTime, fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.nat (h : Reads D u) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ g s, D g s → decodeNat (r s) = u g := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨r, hr, fun g s hs => Option.some.inj (he g s hs)⟩

public theorem Reads.eq (hu : Reads D u) (hv : Reads D v) : Checks D (fun g => u g = v g) := by
  obtain ⟨a, ha, ea⟩ := hu.nat
  obtain ⟨b, hb, eb⟩ := hv.nat
  refine ⟨_, polyNatEq ha hb, fun g s hs => ?_⟩
  rw [ea g s hs, eb g s hs, decide_eq_true_eq]

public theorem Reads.lt (hu : Reads D u) (hv : Reads D v) : Checks D (fun g => u g < v g) := by
  obtain ⟨a, ha, ea⟩ := hu.nat
  obtain ⟨b, hb, eb⟩ := hv.nat
  refine ⟨_, polyNatLt ha hb, fun g s hs => ?_⟩
  rw [ea g s hs, eb g s hs, decide_eq_true_eq]

public theorem Reads.next (hu : Reads D u) (hv : Reads D v) :
    Checks D (fun g => u g + 1 = v g) := by
  obtain ⟨a, ha, ea⟩ := hu.nat
  obtain ⟨b, hb, eb⟩ := hv.nat
  refine ⟨_, ListChecks.polyNatSuccEq ha hb, fun g s hs => ?_⟩
  rw [ea g s hs, eb g s hs, decide_eq_true_eq]

private theorem Checks.congr (h : Checks D P) (he : ∀ g, P g ↔ Q g) : Checks D Q :=
  (show P = Q from funext fun g => propext (he g)) ▸ h

public theorem Checks.and (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g ∧ Q g) := by
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨a, ha, ea⟩ := h'
  refine ⟨_, combine Bool.and hr ha, fun g s hs => ?_⟩
  rw [Bool.and_eq_true, he g s hs, ea g s hs]

public theorem Checks.not (h : Checks D P) : Checks D (fun g => ¬ P g) := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨_, polyNotB hr, fun g s hs => ?_⟩
  simp [← he g s hs]

public theorem Checks.or (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g ∨ Q g) :=
  (h.not.and h'.not).not.congr fun _ => by tauto

public theorem Checks.imp (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g → Q g) :=
  (h.not.or h').congr fun _ => by tauto

public theorem Checks.iff (h : Checks D P) (h' : Checks D Q) : Checks D (fun g => P g ↔ Q g) :=
  ((h.imp h').and (h'.imp h)).congr fun _ => by tauto

public theorem Checks.all {R : Γ → α → Prop} (hl : Reads D l)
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

public theorem Checks.ex {R : Γ → α → Prop} (hl : Reads D l)
    (h : Checks (extend D α) (fun p => R p.1 p.2)) : Checks D (fun g => ∃ a ∈ l g, R g a) :=
  (Checks.all (R := fun g a => ¬ R g a) hl h.not).not.congr fun _ => by simp

public theorem Reads.mem {ns : Γ → List ℕ} (hu : Reads D u) (hl : Reads D ns) :
    Checks D (fun g => u g ∈ ns g) :=
  (Checks.ex (R := fun g a => u g = a) hl (hu.up.eq boundVar)).congr fun _ => by simp

end Tests

/-! ### Checking the input and quantifying over the grid -/

private abbrev Board := ChocoBananaInstance × Certificate

private def ready (b : Board) : Prop :=
  WellFormed b.1 ∧ closed b.2.1 ∧ rows b.1 ∈ b.2.1 ∧ cols b.1 ∈ b.2.1

private def marks (b : Board) (p : Cell b.1) : Mark :=
  (b.2.2.getD p.1 []).getD p.2 (0, 0, 0, 0)

private def accepts (b : Board) : Prop := ready b ∧ valid b.2.1 (marks b)

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyAccepts : PolyRaw (fun b => decide (accepts b)) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or, Bool.decide_or]
  -- Reduce the graph and colour tests before eliminating the dependent cell coordinates.
  simp only [accepts, ready, WellFormed, closed, valid, fill, descends, rectangle, numbered,
    same, paint, areaGraph, grid, inf_adj, boxProd_adj, pathGraph_adj, fromRel_adj,
    decide_eq_decide, decide_eq_true_eq, ne_eq, Prod.ext_iff, Fin.le_def, Fin.ext_iff]
  -- Range over the row and column lengths, never over the value of a binary clue.
  simp only [marks, clue, Prod.forall, Prod.exists, Fin.forall_iff, Fin.exists_iff, exists_prop,
    rows, cols, ← List.mem_range (n := List.length _)]
  simp only [Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist, Bool.beq_eq_decide_eq,
    imp, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### A short certificate on each yes-instance -/

open PolyRaw (length_encode_list_le length_encode_prod)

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
  obtain ⟨ha, hb, hc, hd⟩ := he
  simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have := hs _ ha
  have := hs _ hb
  have := hs _ hc
  have := hs _ hd
  omega

private theorem cert_length {i : ChocoBananaInstance} {N : ℕ} {m : Cell i → Mark}
    (hr : rows i ≤ N) (hcard : rows i * cols i ≤ N) (hm : ∀ p, small N (m p)) :
    (bitEncode (List.range (N + 1), table m)).length ≤ 64 * (N + 1) ^ 2 := by
  have hl := bounded_nat_list_encode_length_le (List.range (N + 1)) (N + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have ht := length_encode_list_le (table m) (cols i * (2 * (7 * N + 3) + 1)) fun row hrow => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
    refine (length_encode_list_le _ (7 * N + 3) ?_).trans (by simp)
    intro e he
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
    exact mark_length (hm (r, c))
  rw [show (table m).length = rows i by simp [table]] at ht
  rw [length_encode_prod]
  dsimp only
  nlinarith [Nat.mul_le_mul_right N hcard]

private theorem short {i : ChocoBananaInstance} (hw : WellFormed i) (hf : ChocoBananaFeasible i) :
    ∃ c : Certificate, accepts (i, c) ∧
      (bitEncode c).length ≤ 64 * ((bitEncode i).length + 1) ^ 2 := by
  let N := (bitEncode i).length
  have hr : rows i ≤ N := PolyRaw.length_le_encode_list i
  have ht := sum_le_of_decode (List.length (α := ℕ)) (fun _ _ h => decoded_list_length_le h)
    (bitDecode_bitEncode i)
  rw [List.map_eq_replicate_iff.mpr hw.2.2, List.sum_replicate, smul_eq_mul] at ht
  have hc : cols i ≤ N := (Nat.le_mul_of_pos_left _ hw.1).trans ht
  have hn : Fintype.card (Cell i) ≤ N := by
    simpa only [Cell, Fintype.card_prod, Fintype.card_fin, rows] using ht
  obtain ⟨m, hv, hs⟩ := complete hf N hn (hw.1.trans_le hr)
  refine ⟨(List.range (N + 1), table m), ⟨⟨hw, ?_, List.mem_range.mpr (Nat.lt_succ_of_le hr),
    List.mem_range.mpr (Nat.lt_succ_of_le hc)⟩, ?_⟩, cert_length hr ht hs⟩
  · intro k hk
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hk)), rfl⟩
  · rw [marks_table]
    exact hv

/-! ### Verifying the actual bit strings -/

/-- **CHOCO BANANA belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chocoBanana_mem_NP :
    chocoBananaDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cm : PolyCanonical Mark :=
    polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have dm : PolyDecodable Mark :=
    polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ChocoBananaFeasible i)
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list (polyCanonical_list cm)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list (polyDecodable_list dm)))
    (fun x => ?_) polyAccepts (fun i c h => ?_) (Polynomial.C 64 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := ChocoBananaInstance) x <;> simp [chocoBananaDec, hx]
  · obtain ⟨⟨hi, hc, -⟩, ha⟩ := of_decide_eq_true h
    exact ⟨hi, sound hc ha⟩
  · rintro i ⟨hw, hf⟩
    simpa using short hw hf

end MetaMathlibExt.Complexity.NPComplete.ChocoBanana
