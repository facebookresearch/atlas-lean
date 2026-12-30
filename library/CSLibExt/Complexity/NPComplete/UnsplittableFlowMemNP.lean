/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnsplittableFlowDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Algebra.BigOperators.Fin

/-!
# UNSPLITTABLE FLOW belongs to NP

The certificate gives a walk for each commodity. Erasing cycles can only decrease loads.
For each edge two lists carry suffix sums: the demands using the edge (zero for other
commodities), and at most `K` copies of the capacity. The second list need never be longer
than the number of commodities, since each demand is bounded by each capacity. Thus even
for binary `K` only addition and comparison are needed. Simple paths use at most as many
edges as the input lists, irrespective of the binary vertex count.

The verifier works on raw frames. `Reads` and `Checks` track what a polynomial-time
operation does on *every* successful decoding, not just canonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnsplittableFlow

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open FlipDistancePointSetTriangulation.Internal.RawArith
  (polyAllSuffixes allSuffixes_decode listSuffixCheck)
open GraphColoring.Verification.Top (decode_delimit_append)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)

-- At each nonempty suffix check a predicate of its head and the remaining list.
private def Suffixes {D : Type} (p : D → List D → Prop) : List D → Prop
  | [] => True
  | b :: bs => p b bs ∧ Suffixes p bs

private theorem checkSuffixes {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {l : A → List B} (hl : Reads l) {p : A → B → List B → Prop}
    (hp : Checks fun z : A × B × List B => p z.1 z.2.1 z.2.2) :
    Checks fun a => Suffixes (p a) (l a) := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, j⟩ := hp
  have hi : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  let test := fun x b t => s (delimit x ++ (delimit b ++ t))
  refine ⟨_, polyAllSuffixes (P := test) ((polyPack polyFirstFrame (polyPack
    (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp hs) hi hr, ?_⟩
  intro x a hx
  rw [allSuffixes_decode (h hx) (Q := fun b t => decide (p a b t)) (by
    intro b t v vs hb ht
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact j (s := delimit x ++ (delimit b ++ t)) (x := (a, v, vs))
      (by simp [decode_delimit_append, hx, hb, ht]))]
  dsimp only
  induction l a with
  | nil => simp [Suffixes, listSuffixCheck]
  | cons _ _ ih => simp only [Suffixes, listSuffixCheck, Bool.and_eq_true, decide_eq_true_eq, ih]

/-! ### Certificate format and checks -/

private abbrev Arc := ℕ × ℕ
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Route := ℕ × List Arc
private abbrev Trace := List (ℕ × ℕ)
private abbrev Certificate := List Route × List (Trace × Trace)
private abbrev Input := UnsplittableFlowInstance × Certificate

private def key (e : Edge) : Sym2 ℕ := s(e.1, e.2.1)
private def pair (a : Arc) : Sym2 ℕ := s(a.1, a.2)
private def start (t : ℕ) (w : List Arc) := (w.headD (t, t)).1

private def WalkOK (E : List Edge) (s t : ℕ) (w : List Arc) : Prop :=
  start t w = s ∧ Suffixes (fun a tail =>
    a.2 = start t tail ∧ ∃ e ∈ E, key e = pair a) w

private def total (z : Trace) := (z.headD (0, 0)).2

private def Adds (z : Trace) : Prop :=
  Suffixes (fun a tail => a.1 + total tail = a.2) z

-- A charge must cover a commodity if its walk uses this edge, in either direction.
private def Covers (e : Edge) (r : Route) (a : ℕ × ℕ) : Prop :=
  key e ∈ r.2.map pair → a.1 = r.1

private def Budget (K : ℕ) (R : List Route) (e : Edge) (z : Trace × Trace) : Prop :=
  List.Forall₂ (Covers e) R z.1 ∧ Adds z.1 ∧ Adds z.2 ∧ z.2.length ≤ K ∧
    (∀ a ∈ z.2, a.1 = e.2.2) ∧ total z.1 ≤ total z.2

private def Accept (q : Input) : Prop :=
  WellFormed q.1 ∧
    List.Forall₂ (fun t r => t.2 = r.1 ∧ WalkOK q.1.2.1 q.1.2.2.1 t.1 r.2)
      q.1.2.2.2.1 q.2.1 ∧
    List.Forall₂ (Budget q.1.2.2.2.2 q.2.1) q.1.2.1 q.2.2

private theorem nodup_map_iff {A B : Type} (f : A → B) (l : List A) :
    Suffixes (fun a tail => ∀ b ∈ tail, ¬f b = f a) l ↔ (l.map f).Nodup := by
  induction l with
  | nil => simp [Suffixes]
  | cons a l ih => simp [Suffixes, ih]

private theorem checkWellFormed : Checks fun q : Input => WellFormed q.1 := by
  have x := (Reads.self (α := Input)).fst
  have e := x.snd.fst
  have t := x.snd.snd.snd.fst
  simp only [WellFormed, ← nodup_map_iff, List.mem_map, Prod.mk.injEq, ne_eq]
  apply Checks.and
  · apply Checks.and
    · apply checkSuffixes e
      apply Checks.all Reads.self.snd.snd
      apply Checks.not
      exact (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst.fst).and
        (Checks.eq Reads.self.snd.snd.fst Reads.self.fst.snd.fst.snd.fst)
    · apply Checks.all e
      apply Checks.and (Checks.lt Reads.self.snd.fst x.fst.lift)
      apply Checks.and (Checks.lt Reads.self.snd.snd.fst x.fst.lift)
      apply Checks.and (Checks.eq Reads.self.snd.fst Reads.self.snd.snd.fst).not
      apply Checks.not
      apply Checks.any e.lift
      exact (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd.fst).and
        (Checks.eq Reads.self.snd.snd.fst Reads.self.fst.snd.fst)
  apply Checks.and
  · apply Checks.all e
    exact Checks.lt (Reads.const 0) Reads.self.snd.snd.snd
  apply Checks.and (Checks.lt x.snd.snd.fst x.fst)
  apply Checks.and
  · apply Checks.all t
    exact Checks.lt Reads.self.snd.fst x.fst.lift
  apply Checks.and
  · apply checkSuffixes t
    apply Checks.all Reads.self.snd.snd
    exact (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst.fst).not
  apply Checks.and
  · apply Checks.not
    apply Checks.any t
    exact Checks.eq Reads.self.snd.fst x.snd.snd.fst.lift
  apply Checks.and
  · apply Checks.all t
    apply Checks.and (Checks.lt (Reads.const 0) Reads.self.snd.snd)
    apply Checks.all e.lift
    exact Decoded.Reads.le Reads.self.fst.snd.snd Reads.self.snd.snd.snd
  exact Checks.lt (Reads.const 0) x.snd.snd.snd.snd

section CheckFields

variable {A : Type} [BitstringEncoding A]

private theorem sameEdge {e : A → Edge} {a : A → Arc} (he : Reads e) (ha : Reads a) :
    Checks fun x => key (e x) = pair (a x) := by
  simp only [key, pair, Sym2.eq_iff]
  exact ((Checks.eq he.fst ha.fst).and (Checks.eq he.snd.fst ha.snd)).or
    ((Checks.eq he.fst ha.snd).and (Checks.eq he.snd.fst ha.fst))

private theorem readStart {t : A → ℕ} {w : A → List Arc} (ht : Reads t) (hw : Reads w) :
    Reads fun x => start (t x) (w x) := by
  have h := Decoded.Reads.getD (BusRouting.Reads.snoc hw (ht.pair ht)) (Reads.const 0) (0, 0)
  have e (l : List Arc) (v : ℕ) : (l ++ [(v, v)]).getD 0 (0, 0) = l.headD (v, v) := by
    cases l <;> rfl
  simp only [e] at h
  exact Reads.fst h

private theorem readTotal {z : A → Trace} (hz : Reads z) : Reads fun a => total (z a) := by
  have e (l : Trace) : l.getD 0 (0, 0) = l.headD (0, 0) := by cases l <;> rfl
  have h := Decoded.Reads.getD hz (Reads.const 0) (0, 0)
  simp only [e] at h
  exact Reads.snd h

private theorem checkAdds {z : A → Trace} (hz : Reads z) : Checks fun a => Adds (z a) := by
  unfold Adds
  apply checkSuffixes hz
  exact Checks.eq (Decoded.Reads.add Reads.self.snd.fst.fst (readTotal Reads.self.snd.snd))
    Reads.self.snd.fst.snd

end CheckFields

private theorem checkRoutes : Checks fun q : Input =>
    List.Forall₂ (fun t r => t.2 = r.1 ∧ WalkOK q.1.2.1 q.1.2.2.1 t.1 r.2)
      q.1.2.2.2.1 q.2.1 := by
  have q := Reads.self (α := Input)
  apply BusRouting.Reads.zip q.fst.snd.snd.snd.fst q.snd.fst
  have d := Reads.self (α := Input × Arc × Route)
  unfold WalkOK
  apply Checks.and (Checks.eq d.snd.fst.snd d.snd.snd.fst)
  apply Checks.and (Checks.eq (readStart d.snd.fst.fst d.snd.snd.snd) d.fst.fst.snd.snd.fst)
  apply checkSuffixes d.snd.snd.snd
  apply Checks.and (Checks.eq Reads.self.snd.fst.snd
    (readStart d.snd.fst.fst.lift Reads.self.snd.snd))
  apply Checks.any d.fst.fst.snd.fst.lift
  exact sameEdge Reads.self.snd Reads.self.fst.snd.fst

private theorem checkBudgets : Checks fun q : Input =>
    List.Forall₂ (Budget q.1.2.2.2.2 q.2.1) q.1.2.1 q.2.2 := by
  have q := Reads.self (α := Input)
  apply BusRouting.Reads.zip q.fst.snd.fst q.snd.snd
  have d := Reads.self (α := Input × Edge × Trace × Trace)
  have l := d.snd.snd.fst
  have r := d.snd.snd.snd
  unfold Budget
  apply Checks.and
  · apply BusRouting.Reads.zip d.fst.snd.fst l
    simp only [Covers, List.mem_map]
    apply Checks.imp
    · apply Checks.any Reads.self.snd.fst.snd
      simp only [eq_comm (a := pair _)]
      exact sameEdge Reads.self.fst.fst.snd.fst Reads.self.snd
    exact Checks.eq Reads.self.snd.snd.fst Reads.self.snd.fst.fst
  apply Checks.and (checkAdds l)
  apply Checks.and (checkAdds r)
  apply Checks.and (Checks.lengthLe r d.fst.fst.snd.snd.snd.snd)
  apply Checks.and
  · apply Checks.all r
    exact Checks.eq Reads.self.snd.fst d.snd.fst.snd.snd.lift
  exact Decoded.Reads.le (readTotal l) (readTotal r)

private theorem checkAccept : Checks Accept :=
  checkWellFormed.and (checkRoutes.and checkBudgets)

/-! ### Walk certificates -/

variable {i : UnsplittableFlowInstance}

private theorem walkOK_cons (E : List Edge) (s t : ℕ) (a : Arc) (w : List Arc) :
    WalkOK E s t (a :: w) ↔ a.1 = s ∧ (∃ e ∈ E, key e = pair a) ∧ WalkOK E a.2 t w := by
  simp only [WalkOK, Suffixes, start, List.headD_cons]
  exact ⟨fun h => ⟨h.1, h.2.1.2, h.2.1.1.symm, h.2.2⟩,
    fun h => ⟨h.1, ⟨h.2.2.1.symm, h.2.1⟩, h.2.2.2⟩⟩

private theorem arc_of_adj {u v : Fin i.1} (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, key e = pair (u.val, v.val) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1.map (fun e => (e.1, e.2.1)) ∨
    (v.val, u.val) ∈ i.2.1.map (fun e => (e.1, e.2.1))) at h
  simp only [List.mem_map, Prod.mk.injEq] at h
  rcases h.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact ⟨e, he, Sym2.eq_iff.mpr (Or.inl h)⟩
  · exact ⟨e, he, Sym2.eq_iff.mpr (Or.inr h)⟩

private theorem walk_of_code (hw : WellFormed i) {u v : Fin i.1} {w : List Arc}
    (h : WalkOK i.2.1 u.val v.val w) :
    ∃ p : (Graph i).Walk u v, p.edges.map (Sym2.map Fin.val) = w.map pair := by
  induction w generalizing u with
  | nil =>
    have he : v = u := Fin.ext h.1
    subst u
    exact ⟨.nil, rfl⟩
  | cons a w ih =>
    obtain ⟨ha, ⟨e, he, hk⟩, htail⟩ := (walkOK_cons ..).mp h
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    have hor : (e.1 = a.1 ∧ e.2.1 = a.2) ∨ (e.1 = a.2 ∧ e.2.1 = a.1) := Sym2.eq_iff.mp hk
    let z : Fin i.1 := ⟨a.2, by omega⟩
    have hadj : (Graph i).Adj u z := by
      refine ⟨fun h => ?_, ?_⟩
      · have : u.val = a.2 := congrArg Fin.val h
        omega
      · rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (List.mem_map.mpr ⟨e, he, Prod.ext (h₁.trans ha) h₂⟩)
        · exact Or.inr (List.mem_map.mpr ⟨e, he, Prod.ext h₁ (h₂.trans ha)⟩)
    obtain ⟨p, hp⟩ := ih (u := z) htail
    refine ⟨.cons hadj p, ?_⟩
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hp, Sym2.map_mk, pair, ha, z]

private theorem code_of_walk {u v : Fin i.1} (p : (Graph i).Walk u v) :
    ∃ w, WalkOK i.2.1 u.val v.val w ∧ p.edges.map (Sym2.map Fin.val) = w.map pair ∧
      (∀ a ∈ w, a.1 < i.1 ∧ a.2 < i.1) ∧ w.map pair ⊆ i.2.1.map key := by
  induction p with
  | nil => exact ⟨[], ⟨rfl, trivial⟩, rfl, by simp, by simp⟩
  | @cons u z v h p ih =>
    obtain ⟨w, hw, he, hb, hm⟩ := ih
    have ha := arc_of_adj h
    refine ⟨(u.val, z.val) :: w, (walkOK_cons ..).mpr ⟨rfl, ha, hw⟩, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.map_cons, he]; rfl
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨u.isLt, z.isLt⟩, hb⟩
    · rw [List.map_cons, List.cons_subset]
      exact ⟨List.mem_map.mpr ha, hm⟩

private theorem code_of_path {u v : Fin i.1} (p : (Graph i).Path u v) :
    ∃ w, WalkOK i.2.1 u.val v.val w ∧ p.1.edges.map (Sym2.map Fin.val) = w.map pair ∧
      (∀ a ∈ w, a.1 < i.1 ∧ a.2 < i.1) ∧ w.length ≤ i.2.1.length := by
  obtain ⟨w, hw, he, hb, hm⟩ := code_of_walk p.1
  have hn : (w.map pair).Nodup := he ▸
    p.2.isTrail.edges_nodup.map (Sym2.map.injective Fin.val_injective)
  exact ⟨w, hw, he, hb, by simpa using hn.length_le_of_subset hm⟩

/-! ### Soundness of the two addition traces -/

private theorem adds_total {z : Trace} (hz : Adds z) : total z = (z.map Prod.fst).sum := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change a.1 + total z = a.2 ∧ Adds z at hz
    rw [List.map_cons, List.sum_cons, ← ih hz.2, hz.1]
    rfl

private theorem budget_bound {K : ℕ} {R : List Route} {e : Edge} {z : Trace × Trace}
    (hb : Budget K R e z) : (z.1.map Prod.fst).sum ≤ K * e.2.2 := by
  obtain ⟨-, h₁, h₂, hl, hv, ht⟩ := hb
  rw [← adds_total h₁]
  refine ht.trans ?_
  rw [adds_total h₂]
  have h := List.sum_le_length_nsmul (z.2.map Prod.fst) e.2.2 fun v h => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact (hv a ha).le
  rw [List.length_map, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hl)

private theorem get_of_length {A : Type} {l : List A} {m : ℕ} (h : m = l.length) :
    ∃ f : Fin m → A, l = List.ofFn f := by
  subst m
  exact ⟨l.get, (List.ofFn_get l).symm⟩

private theorem get_zip {A B : Type} {m : ℕ} {f : Fin m → A} {g : Fin m → B} {p : A → B → Prop}
    (h : List.Forall₂ p (List.ofFn f) (List.ofFn g)) (j : Fin m) : p (f j) (g j) := by
  simpa [List.get_eq_getElem] using h.get (i := j.val) (by simp) (by simp)

private theorem sound {c : Certificate} (h : Accept (i, c)) :
    WellFormed i ∧ UnsplittableFlowFeasible i := by
  classical
  obtain ⟨hw, hr, hb⟩ := h
  refine ⟨hw, fun hs ht => ?_⟩
  obtain ⟨r, he⟩ := get_of_length hr.length_eq
  dsimp only at hr hb he
  rw [he] at hr hb
  conv at hr => arg 2; rw [← List.ofFn_get i.2.2.2.1]
  have routes := get_zip hr
  have reach (j : Fin i.2.2.2.1.length) :
      ∃ p : (Graph i).Path ⟨i.2.2.1, hs⟩ ⟨(i.2.2.2.1.get j).1, ht j⟩,
        p.1.edges.map (Sym2.map Fin.val) ⊆ (r j).2.map pair := by
    obtain ⟨p, hp⟩ := walk_of_code hw (u := ⟨i.2.2.1, hs⟩)
      (v := ⟨(i.2.2.2.1.get j).1, ht j⟩) (routes j).2
    exact ⟨p.toPath, hp ▸ List.map_subset _ p.edges_toPath_subset_edges⟩
  choose paths hpaths using reach
  refine ⟨paths, fun e he => ?_⟩
  obtain ⟨k, hk⟩ := List.get_of_mem he
  obtain ⟨z, hz⟩ : ∃ z, Budget i.2.2.2.2 (List.ofFn r) e z := by
    rw [← hk]
    exact ⟨_, hb.get k.isLt (by rw [← hb.length_eq]; exact k.isLt)⟩
  have hl := hz.1.length_eq
  rw [List.length_ofFn] at hl
  obtain ⟨a, ha⟩ := get_of_length hl
  have hc := hz.1
  rw [ha] at hc
  refine le_trans ?_ (budget_bound hz)
  rw [ha, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i hmem
    exact ((routes j).1.trans (get_zip hc j (hpaths j hmem)).symm).le
  · exact Nat.zero_le _

/-! ### Short certificates -/

-- Store the current summand and sum of the entire suffix at each position.
private def traceOf : List ℕ → Trace
  | [] => []
  | a :: l => (a, a + l.sum) :: traceOf l

private theorem traceOf_spec (l : List ℕ) :
    Adds (traceOf l) ∧ total (traceOf l) = l.sum ∧ (traceOf l).map Prod.fst = l := by
  induction l with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons a l ih =>
    exact ⟨⟨congrArg (a + ·) ih.2.1, ih.1⟩, by simp [total, traceOf],
      by simp [traceOf, ih.2.2]⟩

private theorem traceOf_length (l : List ℕ) : (traceOf l).length = l.length := by
  rw [← List.length_map Prod.fst, (traceOf_spec l).2.2]

private theorem traceOf_entry {l : List ℕ} {a : Arc} (h : a ∈ traceOf l) :
    a.1 ≤ a.2 ∧ a.2 ≤ l.sum := by
  induction l with
  | nil => simp [traceOf] at h
  | cons b l ih =>
    rw [traceOf, List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | h
    · exact ⟨Nat.le_add_right .., le_rfl⟩
    · exact ⟨(ih h).1, (ih h).2.trans (Nat.le_add_left ..)⟩

private theorem traceOf_size {l : List ℕ} {N : ℕ} (hl : l.length ≤ N)
    (hb : ∀ a ∈ l, a.size ≤ N) : (bitEncode (traceOf l)).length ≤ N * (12 * N + 3) := by
  have hs : l.sum < 2 ^ (2 * N) := by
    have h := List.sum_le_length_nsmul l (2 ^ N) fun a ha => (Nat.size_le.mp (hb a ha)).le
    rw [smul_eq_mul] at h
    rw [two_mul, pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hl Nat.lt_two_pow_self)
      (by positivity))
  refine (length_bitEncode_list_le (m := 6 * N + 1) (l := traceOf l) ?_).trans
    (Nat.mul_le_mul (by rwa [traceOf_length]) (by omega))
  intro a ha
  obtain ⟨h₁, h₂⟩ := traceOf_entry ha
  have h₂' : a.2.size ≤ 2 * N := Nat.size_le.mpr (lt_of_le_of_lt h₂ hs)
  have := Nat.size_le_size h₁
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

-- Saturating the number of capacity copies at the number of commodities keeps the
-- certificate short even when `K` exceeds the length of the input.
private theorem make_budget {m K N : ℕ} {r : Fin m → Route} {e : Edge}
    (hm : m ≤ N) (hc : e.2.2.size ≤ N) (hd : ∀ j, (r j).1 ≤ e.2.2)
    (hload : (∑ j ∈ Finset.univ.filter fun j => key e ∈ (r j).2.map pair, (r j).1) ≤
      K * e.2.2) :
    ∃ z, Budget K (List.ofFn r) e z ∧ (bitEncode z).length ≤ 3 * (N * (12 * N + 3)) + 1 := by
  let charges := List.ofFn fun j => if key e ∈ (r j).2.map pair then (r j).1 else 0
  let copies := List.replicate (min K m) e.2.2
  have hl : charges.length = m := List.length_ofFn
  have hb : ∀ a ∈ charges, a ≤ e.2.2 := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    split
    · exact hd j
    · exact Nat.zero_le _
  have hle : charges.sum ≤ copies.sum := by
    have h := List.sum_le_length_nsmul charges e.2.2 hb
    rw [smul_eq_mul, hl] at h
    have hk : charges.sum ≤ K * e.2.2 := by
      rw [Finset.sum_filter] at hload
      simpa only [charges, List.sum_ofFn] using hload
    unfold copies
    rw [List.sum_replicate, smul_eq_mul]
    rcases le_total K m with hkm | hmk
    · rwa [min_eq_left hkm]
    · rwa [min_eq_right hmk]
  obtain ⟨ha, hta, hma⟩ := traceOf_spec charges
  obtain ⟨hb', htb, hmb⟩ := traceOf_spec copies
  refine ⟨(traceOf charges, traceOf copies), ⟨?_, ha, hb', ?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    apply (List.forall₂_map_right_iff
      (R := fun (r : Route) a => key e ∈ r.2.map pair → a = r.1)
      (f := Prod.fst (β := ℕ))).mp
    rw [hma]
    refine List.forall₂_iff_get.mpr ⟨by simp [hl], fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem, charges, List.getElem_ofFn]
    exact fun h => ite_eq_left h
  · simp [traceOf_length, copies]
  · intro a h
    have := List.mem_map_of_mem (f := Prod.fst) h
    rw [hmb] at this
    exact (List.mem_replicate.mp this).2
  · exact hta.le.trans (hle.trans htb.ge)
  · have h₁ := traceOf_size (hl.le.trans hm) fun a ha => (Nat.size_le_size (hb a ha)).trans hc
    have h₂ := traceOf_size (l := copies) (N := N)
      (by simpa [copies] using (min_le_right K m).trans hm) fun a ha => by
        rw [(List.mem_replicate.mp ha).2]
        exact hc
    simp only [length_bitEncode_prod]
    omega

private theorem complete {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : UnsplittableFlowFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 150 * (x.length + 1) ^ 3 ∧ Accept (i, c) := by
  classical
  let N := x.length + 1
  -- Bound the binary sizes, not the values, even on noncanonical input strings.
  obtain ⟨a, b, hx', ha, hb⟩ := decoded_pair_parts hx
  obtain ⟨c, d, hb', hedge, hd'⟩ := decoded_pair_parts hb
  obtain ⟨f, g, hd'', -, hg⟩ := decoded_pair_parts hd'
  obtain ⟨r, t, hg', hsink, -⟩ := decoded_pair_parts hg
  have sizes : a.length ≤ x.length ∧ c.length ≤ x.length ∧ r.length ≤ x.length := by
    rw [hx', hb', hd'', hg']
    simp only [List.length_append, length_delimit]
    omega
  have hn : i.1.size ≤ N := by
    rw [← (Option.some.inj ha : decodeNat a = i.1)]
    exact (size_decodeNat_le a).trans (Nat.succ_le_succ sizes.1)
  have hE : i.2.1.length ≤ N := (decoded_list_length_le hedge).trans
    (sizes.2.1.trans (Nat.le_succ _))
  have hT : i.2.2.2.1.length ≤ N := (decoded_list_length_le hsink).trans
    (sizes.2.2.trans (Nat.le_succ _))
  have weight (q : List Bool) (v : Arc) (hv : bitDecode q = some v) : v.2.size ≤ q.length := by
    obtain ⟨p, z, rfl, -, hz⟩ := decoded_pair_parts hv
    have := size_decodeNat_le z
    rw [Option.some.inj hz] at this
    simp only [List.length_append, length_delimit]
    omega
  have hc (e : Edge) (he : e ∈ i.2.1) : e.2.2.size ≤ N := by
    have h := sum_le_of_decode (fun e : Edge => e.2.2.size) (fun q v h =>
      (weight _ v.2 (decode_pair_fields h).2).trans (length_afterFrame_le q)) hedge
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Edge => e.2.2.size) he)).trans
      (h.trans (sizes.2.1.trans (Nat.le_succ _)))
  have hd (t : Arc) (ht : t ∈ i.2.2.2.1) : t.2.size ≤ N := by
    have h := sum_le_of_decode (fun t : Arc => t.2.size) weight hsink
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : Arc => t.2.size) ht)).trans
      (h.trans (sizes.2.2.trans (Nat.le_succ _)))
  obtain ⟨paths, hcap⟩ := hf hw.2.2.1 (fun j => hw.2.2.2.1 _ (List.get_mem _ j))
  choose w hwk hedge hvertices hlen using fun j => code_of_path (paths j)
  let r : Fin i.2.2.2.1.length → Route := fun j => ((i.2.2.2.1.get j).2, w j)
  have budgets (k : Fin i.2.1.length) : ∃ z, Budget i.2.2.2.2 (List.ofFn r) (i.2.1.get k) z ∧
      (bitEncode z).length ≤ 3 * (N * (12 * N + 3)) + 1 := by
    have hk := List.get_mem i.2.1 k
    apply make_budget hT (hc _ hk) (fun j => (hw.2.2.2.2.2.2.1 _ (List.get_mem _ j)).2 _ hk)
    simpa only [hedge, r, key] using! hcap _ hk
  choose z hz hsz using budgets
  refine ⟨(List.ofFn r, List.ofFn z), ?_, hw, ?_, ?_⟩
  · have hr : ∀ a ∈ List.ofFn r,
        (bitEncode a).length ≤ 2 * N + 1 + N * (6 * N + 3) := by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hwsize := length_bitEncode_list_le (m := 3 * N + 1) (l := w j) fun b hb => by
        obtain ⟨h₁, h₂⟩ := hvertices j b hb
        have := (Nat.size_le_size h₁.le).trans hn
        have := (Nat.size_le_size h₂.le).trans hn
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        omega
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (hd _ (List.get_mem _ j))) _) (hwsize.trans (Nat.mul_le_mul ((hlen j).trans hE)
          (by omega)))
    have h₁ := length_bitEncode_list_le hr
    have h₂ := length_bitEncode_list_le (l := List.ofFn z) fun a ha => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact hsz k
    rw [List.length_ofFn] at h₁ h₂
    have hr' := h₁.trans (Nat.mul_le_mul_right _ hT)
    have hz' := h₂.trans (Nat.mul_le_mul_right _ hE)
    rw [length_bitEncode_prod]
    dsimp only [N] at hr' hz' ⊢
    nlinarith [Nat.zero_le (x.length ^ 3)]
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨rfl, hwk ⟨j, hj⟩⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact hz ⟨j, hj⟩

/-- **UNSPLITTABLE FLOW belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unsplittableFlow_mem_NP :
    unsplittableFlowDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hl := polyDecodable_list hp
  have hi : PolyDecodable UnsplittableFlowInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hp))
      (polyDecodable_prod hn (polyDecodable_prod hl hn)))
  have hc : PolyDecodable Certificate := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn hl)) (polyDecodable_list (polyDecodable_prod hl hl))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ UnsplittableFlowFeasible i)
    (check := fun i c => Accept (i, c)) hi hc (Polynomial.C 150 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) checkAccept (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := UnsplittableFlowInstance) x <;> simp [unsplittableFlowDec, hx]
  · obtain ⟨c, hl, ha⟩ := complete hx hg.1 hg.2
    exact ⟨c, ha, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.UnsplittableFlow
