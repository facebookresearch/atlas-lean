/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Dynamics.PeriodicPts.Lemmas
import MathlibExt.Computability.TuringMachine.Composition

/-!
# PIPE LINK is NP-complete

`pipeLink_npComplete` combines a polynomial-time circuit verifier with a reduction from
exact hitting set. The reduction uses an explicit matrix of fixed-size tiles. Horizontal
strands enforce a common choice along each row, and a column must break at exactly one
selected incidence. The proofs below certify the paths through each tile, including all
crossings, and compose their boundary conditions across the rectangle.

A certificate lists the departure square of each step, without a second copy of the start.
Zipping this list with a one-place rotation gives all darts, including the closing dart. The
same operation on the darts checks the crossing rule even when the loop starts at a crossing.
The verifier compares unordered pairs of endpoints to detect repeated segments.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeLink

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability SimpleGraph
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Coord := ℕ × ℕ
private abbrev Cell (i : PipeLinkInstance) := Fin (rows i) × Fin (cols i)

variable {i : PipeLinkInstance}

private def coord (v : Cell i) : Coord := (v.1, v.2)

private theorem coord_inj : Function.Injective (coord (i := i)) := by
  intro v w h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private def cells (i : PipeLinkInstance) : List Coord :=
  (List.range (rows i)).flatMap fun r => (List.range (cols i)).map fun c => (r, c)

private theorem in_cells {x : Coord} : x ∈ cells i ↔ ∃ v : Cell i, coord v = x := by
  obtain ⟨r, c⟩ := x
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hr, _, hc, rfl, rfl⟩
    exact ⟨(⟨_, hr⟩, ⟨_, hc⟩), rfl⟩
  · rintro ⟨⟨r, c⟩, h⟩
    exact ⟨_, r.isLt, _, c.isLt, Prod.mk.inj h⟩

private theorem all_cells {P : Coord → Prop} :
    (∀ x ∈ cells i, P x) ↔ ∀ v : Cell i, P (coord v) := by
  constructor
  · exact fun h v => h _ (in_cells.mpr ⟨v, rfl⟩)
  · intro h x hx
    obtain ⟨v, rfl⟩ := in_cells.mp hx
    exact h v

private def entry (i : PipeLinkInstance) (x : Coord) := (i.getD x.1 []).getD x.2 0

private def inside (i : PipeLinkInstance) (x : Coord) : Prop :=
  (x.1 = 0 → entry i x ∉ [2, 3, 6, 7]) ∧
  (x.1 + 1 = rows i → entry i x ∉ [2, 4, 5, 7]) ∧
  (x.2 = 0 → entry i x ∉ [1, 5, 6, 7]) ∧
  (x.2 + 1 = cols i → entry i x ∉ [1, 3, 4, 7])

private def adjacent (v w : Coord) : Prop :=
  (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) ∧ v.2 = w.2 ∨
  (v.2 + 1 = w.2 ∨ w.2 + 1 = v.2) ∧ v.1 = w.1

private theorem adjacent_iff (v w : Cell i) : adjacent (coord v) (coord w) ↔ (Grid i).Adj v w := by
  simp only [adjacent, coord, Grid, boxProd_adj, pathGraph_adj, Fin.val_inj]

private def opens (p : ℕ) (v w : Coord) : Prop :=
  (w.1 + 1 = v.1 ∧ w.2 = v.2 ∧ p ∈ [2, 3, 6, 7]) ∨
  (v.1 + 1 = w.1 ∧ w.2 = v.2 ∧ p ∈ [2, 4, 5, 7]) ∨
  (w.1 = v.1 ∧ w.2 + 1 = v.2 ∧ p ∈ [1, 5, 6, 7]) ∨
  (w.1 = v.1 ∧ v.2 + 1 = w.2 ∧ p ∈ [1, 3, 4, 7])

private theorem opens_iff (p : ℕ) (v w : Cell i) :
    opens p (coord v) (coord w) ↔ OpensToward p v w := by
  simp only [opens, coord, OpensToward, Fin.val_inj]

private def cyclic {α : Type} (l : List α) := l.zip (l.rotate 1)

private def segment (e : Coord × Coord) := s(e.1, e.2)

private def straight (a b c : Coord) :=
  a.1 + c.1 = b.1 + b.1 ∧ a.2 + c.2 = b.2 + b.2

private def respects (i : PipeLinkInstance) (z : List Coord) : Prop :=
  ((cyclic z).map segment).Nodup ∧
  (∀ v ∈ cells i, v ∈ z) ∧
  (∀ v ∈ cells i, ∀ w ∈ cells i, entry i v ≠ 0 → adjacent v w →
    (s(v, w) ∈ (cyclic z).map segment ↔ opens (entry i v) v w)) ∧
  ∀ d ∈ cyclic (cyclic z), ¬ straight d.1.1 d.1.2 d.2.2 → z.count d.1.2 ≤ 1

private def valid (i : PipeLinkInstance) (z : List Coord) : Prop :=
  WellFormed i ∧ 0 < z.length ∧ (∀ a ∈ z, a ∈ cells i) ∧
  (∀ e ∈ cyclic z, adjacent e.1 e.2) ∧ respects i z

/-! ### Comparison with closed walks -/

private theorem walk_of_steps (v u : Cell i) (l : List Coord)
    (hb : ∀ a ∈ l, a ∈ cells i)
    (hs : ∀ e ∈ (coord v :: l).zip (l ++ [coord u]), adjacent e.1 e.2) :
    ∃ c : (Grid i).Walk v u, c.support.map coord = (coord v :: l) ++ [coord u] := by
  induction l generalizing v with
  | nil =>
    have h := (adjacent_iff v u).mp (hs (coord v, coord u) (by simp))
    exact ⟨.cons h .nil, rfl⟩
  | cons a l ih =>
    obtain ⟨w, rfl⟩ := in_cells.mp (hb a List.mem_cons_self)
    simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons] at hs
    obtain ⟨c, hc⟩ := ih w (fun b h => hb b (List.mem_cons_of_mem _ h)) hs.2
    exact ⟨.cons ((adjacent_iff v w).mp hs.1) c, by simp [hc]⟩

variable {u : Cell i}

private def word (c : (Grid i).Walk u u) := c.support.dropLast.map coord

private def encodeDart (d : (Grid i).Dart) := (coord d.fst, coord d.snd)

private theorem cyclic_word (c : (Grid i).Walk u u) : cyclic (word c) = c.darts.map encodeDart := by
  symm
  apply List.zip_of_prod
  · rw [List.map_map]
    change c.darts.map (coord ∘ (·.fst)) = _
    rw [← List.map_map, c.map_fst_darts]; rfl
  · rw [List.map_map]
    change c.darts.map (coord ∘ (·.snd)) = _
    rw [← List.map_map, c.map_snd_darts, word, ← List.map_rotate]
    congr 1
    have h := c.dropLast_support_concat
    cases hl : c.support.dropLast with
    | nil => rw [hl, List.nil_append] at h; rw [← h]; rfl
    | cons a l =>
      rw [hl, ← c.cons_tail_support, List.cons_append, List.cons.injEq] at h
      rw [List.rotate_cons_succ, List.rotate_zero, h.1, h.2]

private theorem segment_word (c : (Grid i).Walk u u) :
    (cyclic (word c)).map segment = c.edges.map (Sym2.map coord) := by
  rw [cyclic_word, c.edges_eq_map_darts, List.map_map, List.map_map]
  rfl

private theorem respects_word (c : (Grid i).Walk u u) (hne : c ≠ .nil) :
    respects i (word c) ↔ c.IsCircuit ∧ Solves i c := by
  have mem (x : Cell i) : coord x ∈ word c ↔ x ∈ c.support := by
    rw [word, List.mem_map_of_injective coord_inj]
    cases c with
    | nil => contradiction
    | cons h p =>
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]
      conv => rhs; rw [← p.dropLast_support_concat]
      simp only [List.mem_cons, List.mem_append]
      tauto
  have edge (x y : Cell i) : s(coord x, coord y) ∈ c.edges.map (Sym2.map coord) ↔
      s(x, y) ∈ c.edges := by
    rw [← Sym2.map_mk, List.mem_map_of_injective (Sym2.map.injective coord_inj)]
  have turn : cyclic (cyclic (word c)) =
      (cyclic c.darts).map (Prod.map encodeDart encodeDart) := by
    rw [cyclic_word, cyclic, ← List.map_rotate, List.zip_map]; rfl
  have occ (x : Cell i) : (word c).count (coord x) = c.support.tail.count x := by
    rw [word, List.count_map_of_injective _ _ coord_inj,
      c.tail_support_perm_dropLast_support.count_eq]
  have hn : (c.edges.map (Sym2.map coord)).Nodup ↔ c.edges.Nodup :=
    ⟨List.Nodup.of_map _, fun h => h.map (Sym2.map.injective coord_inj)⟩
  simp only [respects, segment_word, hn, all_cells, mem, adjacent_iff, edge, opens_iff,
    turn, List.forall_mem_map, Prod.map_fst, Prod.map_snd, encodeDart, occ, straight,
    Walk.isCircuit_def, Walk.isTrail_def, hne, ne_eq, not_false_eq_true, and_true, Solves, two_mul]
  rfl

private theorem sound (z : List Coord) (h : valid i z) : WellFormed i ∧ PipeLinkFeasible i := by
  obtain ⟨hw, hl, hb, hs, hr⟩ := h
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hl)
  obtain ⟨v, rfl⟩ := in_cells.mp (hb a List.mem_cons_self)
  rw [cyclic, List.rotate_cons_succ, List.rotate_zero] at hs
  obtain ⟨c, hc⟩ := walk_of_steps v v l (fun b h => hb b (List.mem_cons_of_mem _ h)) hs
  have he : word c = coord v :: l := by
    rw [word, List.map_dropLast, hc, List.dropLast_append_of_ne_nil (by simp : [coord v] ≠ [])]
    simp
  have hn : c ≠ .nil := by rintro rfl; simp [word] at he
  exact ⟨hw, v, c, (respects_word c hn).mp (he.symm ▸ hr)⟩

private theorem complete (hw : WellFormed i) {c : (Grid i).Walk u u} (hc : c.IsCircuit)
    (hs : Solves i c) : valid i (word c) := by
  refine ⟨hw, ?_, ?_, ?_, (respects_word c hc.ne_nil).mpr ⟨hc, hs⟩⟩
  · simpa [word] using Nat.pos_of_ne_zero (mt Walk.length_eq_zero_iff.mp hc.not_nil)
  · rw [word, List.forall_mem_map]
    exact fun x _ => in_cells.mpr ⟨x, rfl⟩
  · rw [cyclic_word, List.forall_mem_map]
    exact fun d _ => (adjacent_iff _ _).mpr d.adj

-- The board is explicit. Its area is at most the raw input length, even for noncanonical codes.
private theorem short {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    {c : (Grid i).Walk u u} (hc : c.IsCircuit) :
    (bitEncode (word c)).length ≤ x.length ^ 2 * (2 * (3 * x.length + 1) + 1) := by
  classical
  have ha : rows i * cols i ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hx
    rw [List.map_congr_left (g := fun _ => cols i) (fun row hr => hw.2.2.1 row hr)] at h
    simpa [rows] using h
  have hl : (word c).length ≤ x.length ^ 2 := by
    have h := hc.isTrail.length_le_card_edgeFinset.trans (Grid i).card_edgeFinset_le_card_choose_two
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    simpa [word] using h.trans ((Nat.choose_le_choose _ ha).trans (Nat.choose_le_pow _ _))
  refine (MinimumEquivalentDigraph.length_encode_list_le _ (3 * x.length + 1) ?_).trans
    (Nat.mul_le_mul_right _ hl)
  rw [word, List.forall_mem_map]
  intro v _
  have hr := v.1.isLt.trans_le ((Nat.le_mul_of_pos_right _ hw.2.1).trans ha)
  have hk := v.2.isLt.trans_le ((Nat.le_mul_of_pos_left _ hw.1).trans ha)
  have := Nat.size_le.mpr (hr.trans Nat.lt_two_pow_self)
  have := Nat.size_le.mpr (hk.trans Nat.lt_two_pow_self)
  rw [coord, PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
  omega

/-! ### Polynomial-time checks on decoded lists -/

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

open Classical in
private def Test (P : α → Prop) : Prop := PolyRaw fun x => decide (P x)

namespace Test

variable {P Q : α → Prop} {f g : α → ℕ}

private theorem of_iff {b : α → Bool} (h : PolyRaw b) (e : ∀ x, b x = true ↔ P x) : Test P :=
  h.congr fun x => by
    classical
    rw [Bool.eq_iff_iff, decide_eq_true_iff, e]

private theorem congr (h : Test P) (e : ∀ x, P x ↔ Q x) : Test Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

private theorem both (hp : Test P) (hq : Test Q) : Test fun x => P x ∧ Q x :=
  of_iff (PolyRaw.boolOp Bool.and hp hq) fun _ => by simp

private theorem either (hp : Test P) (hq : Test Q) : Test fun x => P x ∨ Q x :=
  of_iff (PolyRaw.boolOp Bool.or hp hq) fun _ => by simp

private theorem neg (hp : Test P) : Test fun x => ¬ P x :=
  of_iff (PolyRaw.boolOp (fun b _ => !b) hp hp) fun _ => by simp

private theorem implies (hp : Test P) (hq : Test Q) : Test fun x => P x → Q x :=
  (hp.neg.either hq).congr fun _ => imp_iff_not_or.symm

private theorem iff (hp : Test P) (hq : Test Q) : Test fun x => P x ↔ Q x :=
  ((hp.implies hq).both (hq.implies hp)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem eq (hf : PolyRaw f) (hg : PolyRaw g) : Test fun x => f x = g x :=
  of_iff ((hf.pair hg).comp PolyRaw.natEq) fun _ => by simp

private theorem lt (hf : PolyRaw f) (hg : PolyRaw g) : Test fun x => f x < g x :=
  of_iff ((hf.pair hg).comp PolyRaw.natLt) fun _ => by simp

private theorem le (hf : PolyRaw f) (hg : PolyRaw g) : Test fun x => f x ≤ g x :=
  (lt hg hf).neg.congr fun _ => not_lt

private theorem coordEq {v w : α → Coord} (hv : PolyRaw v) (hw : PolyRaw w) :
    Test fun x => v x = w x := by
  refine ((eq (hv.comp PolyRaw.fst) (hw.comp PolyRaw.fst)).both
    (eq (hv.comp PolyRaw.snd) (hw.comp PolyRaw.snd))).congr ?_
  exact fun _ => Prod.ext_iff.symm

private theorem segEq {v w a b : α → Coord} (hv : PolyRaw v) (hw : PolyRaw w) (ha : PolyRaw a)
    (hb : PolyRaw b) : Test fun x => s(v x, w x) = s(a x, b x) :=
  (((coordEq hv ha).both (coordEq hw hb)).either
    ((coordEq hv hb).both (coordEq hw ha))).congr fun _ => Sym2.eq_iff.symm

private theorem filter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : Test fun t : α × β => p t.1 t.2 = true) : PolyRaw fun x => (l x).filter (p x) := by
  have h : PolyRaw fun t : α × β => p t.1 t.2 := PolyRaw.congr hp fun _ => by simp
  refine (hl.listFlatMap (f := fun x a => if p x a then [a] else [])
    (h.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons a as ih => cases he : p x a <;> simp [he, ih]

private theorem all {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Test fun t : α × β => p t.1 t.2) : Test fun x => ∀ a ∈ l x, p x a := by
  classical
  have h := filter (p := fun x a => decide (¬ p x a)) hl (hp.neg.congr fun _ => by simp)
  exact (eq (h.comp PolyRaw.length) (PolyRaw.const 0)).congr fun _ =>
    by simp [List.filter_eq_nil_iff]

-- The keys need not have an encoding: it suffices to compare them in polynomial time.
private theorem count {γ : Type} [BEq γ] [LawfulBEq γ] {l : α → List β} {k : β → γ}
    {a : α → γ} (hl : PolyRaw l) (he : Test fun t : α × β => k t.2 = a t.1) :
    PolyRaw fun x => ((l x).map k).count (a x) := by
  have h := filter (p := fun x b => k b == a x) hl (he.congr fun _ => by simp)
  exact (h.comp PolyRaw.length).congr fun _ => by
    simp only [List.count_eq_length_filter, List.filter_map, List.length_map, Function.comp_def]

private theorem member {γ : Type} {l : α → List β} {k : β → γ} {a : α → γ} (hl : PolyRaw l)
    (he : Test fun t : α × β => k t.2 = a t.1) : Test fun x => a x ∈ (l x).map k :=
  (all (p := fun x b => k b ≠ a x) hl he.neg).neg.congr fun _ => by simp [List.mem_map]

private theorem unique {γ : Type} [BEq γ] [LawfulBEq γ] {l : α → List β} {k : β → γ}
    (hl : PolyRaw l) (he : Test fun t : (α × β) × β => k t.2 = k t.1.2) :
    Test fun x => ((l x).map k).Nodup := by
  have h := count (a := fun t : α × β => k t.2) (k := k) (PolyRaw.fst.comp hl) he
  refine (all (p := fun x b => ((l x).map k).count (k b) ≤ 1) hl
    (le h (PolyRaw.const 1))).congr fun x => ?_
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro hf a
    by_cases ha : a ∈ (l x).map k
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hf b hb
    · simp [List.count_eq_zero_of_not_mem ha]
  · exact fun hf b _ => hf (k b)

end Test

private theorem polyCyclic {l : α → List β} (hl : PolyRaw l) : PolyRaw fun x => cyclic (l x) := by
  have ht : PolyRaw fun l : List β => l.tail := by
    refine ⟨afterFrame, polyAfterFrame, ?_⟩
    rintro (_ | ⟨a, l⟩)
    · exact afterFrame_nil
    · rw [PolyRaw.encode_cons, afterFrame_delimit]; rfl
  have h := (hl.pair (PolyRaw.const 0)).comp PolyRaw.dropTakeOne
  have hr : PolyRaw fun x => (l x).rotate 1 := by
    refine ((hl.comp ht).append h).congr fun x => ?_
    cases l x <;> simp [List.rotate_cons_succ]
  exact (hl.pair hr).comp PolyRaw.zip

private theorem polyGet {d : β} (hd : bitEncode d = []) {l : α → List β} {n : α → ℕ}
    (hl : PolyRaw l) (hn : PolyRaw n) : PolyRaw fun x => (l x).getD (n x) d := by
  have hh : PolyRaw fun l : List β => l.headD d := by
    refine ⟨firstFrame, polyFirstFrame, ?_⟩
    rintro (_ | ⟨a, l⟩)
    · exact firstFrame_nil.trans hd.symm
    · rw [PolyRaw.encode_cons, firstFrame_delimit]; rfl
  refine (((hl.pair hn).comp PolyRaw.dropTakeOne).comp hh).congr fun x => ?_
  by_cases h : n x < (l x).length
  · rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]; rfl
  · simp [List.drop_eq_nil_of_le (not_lt.mp h), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (not_lt.mp h)]

/-! ### Running time of the verifier -/

open PolyRaw (fst snd const)

private theorem polyRows {b : α → PipeLinkInstance} (hb : PolyRaw b) :
    PolyRaw fun x => rows (b x) := hb.comp PolyRaw.length

private theorem polyTop {b : α → PipeLinkInstance} (hb : PolyRaw b) :
    PolyRaw fun x => (b x).headD [] := by
  simpa only [List.headD_eq_getD] using
    polyGet (d := ([] : List ℕ)) rfl hb (const 0)

private theorem polyCells {b : α → PipeLinkInstance} (hb : PolyRaw b) :
    PolyRaw fun x => cells (b x) := by
  refine (hb.comp PolyRaw.rangeLength).listFlatMap
    (f := fun x r => (List.range (cols (b x))).map fun c => (r, c)) ?_
  exact ((polyTop (fst.comp hb)).comp PolyRaw.rangeLength).listMap
    (f := fun (t : α × ℕ) c => (t.2, c)) ((fst.comp snd).pair snd)

private theorem polyEntry {b : α → PipeLinkInstance} {v : α → Coord}
    (hb : PolyRaw b) (hv : PolyRaw v) : PolyRaw fun x => entry (b x) (v x) :=
  polyGet (d := 0) rfl (polyGet (d := ([] : List ℕ)) rfl hb (hv.comp fst)) (hv.comp snd)

private theorem codes {p : α → ℕ} (hp : PolyRaw p) (l : List ℕ) : Test fun x => p x ∈ l := by
  simpa using Test.member (k := id) (a := p) (const l) (Test.eq snd (fst.comp hp))

private theorem polyWell {b : α → PipeLinkInstance} (hb : PolyRaw b) :
    Test fun x => WellFormed (b x) := by
  have hr := polyRows hb
  have hc := (polyTop hb).comp PolyRaw.length
  have hp : PolyRaw fun t : α × Coord => entry (b t.1) t.2 := polyEntry (fst.comp hb) snd
  have hrow : Test fun x => ∀ row ∈ b x, row.length = cols (b x) := by
    apply Test.all hb
    exact Test.eq (snd.comp PolyRaw.length) (fst.comp hc)
  have hnum : Test fun x => ∀ row ∈ b x, ∀ p ∈ row, p ≤ 7 := by
    apply Test.all hb
    apply Test.all snd
    exact Test.le snd (const 7)
  have hi : Test fun x => ∀ v ∈ cells (b x), inside (b x) v := by
    apply Test.all (polyCells hb)
    have r : PolyRaw fun t : α × Coord => t.2.1 := snd.comp fst
    have c : PolyRaw fun t : α × Coord => t.2.2 := snd.comp snd
    refine Test.both ((Test.eq r (const 0)).implies (codes hp _).neg) ?_
    refine Test.both ((Test.eq (r.comp PolyRaw.succ) (fst.comp hr)).implies (codes hp _).neg) ?_
    exact ((Test.eq c (const 0)).implies (codes hp _).neg).both
      ((Test.eq (c.comp PolyRaw.succ) (fst.comp hc)).implies (codes hp _).neg)
  refine (Test.lt (const 0) hr).both ((Test.lt (const 0) hc).both (hrow.both (hnum.both ?_)))
  exact hi.congr fun _ => all_cells

private theorem polyAdj {v w : α → Coord} (hv : PolyRaw v) (hw : PolyRaw w) :
    Test fun x => adjacent (v x) (w x) := by
  have side {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :=
    (Test.eq (ha.comp PolyRaw.succ) hb).either (Test.eq (hb.comp PolyRaw.succ) ha)
  exact ((side (hv.comp fst) (hw.comp fst)).both (Test.eq (hv.comp snd) (hw.comp snd))).either
    ((side (hv.comp snd) (hw.comp snd)).both (Test.eq (hv.comp fst) (hw.comp fst)))

private theorem polyOpens {p : α → ℕ} {v w : α → Coord} (hp : PolyRaw p) (hv : PolyRaw v)
    (hw : PolyRaw w) : Test fun x => opens (p x) (v x) (w x) := by
  have r := hv.comp fst
  have c := hv.comp snd
  have s := hw.comp fst
  have d := hw.comp snd
  refine Test.either ((Test.eq (s.comp PolyRaw.succ) r).both ((Test.eq d c).both (codes hp _))) ?_
  refine Test.either ((Test.eq (r.comp PolyRaw.succ) s).both ((Test.eq d c).both (codes hp _))) ?_
  exact ((Test.eq s r).both ((Test.eq (d.comp PolyRaw.succ) c).both (codes hp _))).either
    ((Test.eq s r).both ((Test.eq (c.comp PolyRaw.succ) d).both (codes hp _)))

private theorem polyStraight {a b c : α → Coord} (ha : PolyRaw a) (hb : PolyRaw b)
    (hc : PolyRaw c) : Test fun x => straight (a x) (b x) (c x) := by
  have axis {f : Coord → ℕ} (hf : PolyRaw f) := Test.eq ((ha.comp hf).natAdd (hc.comp hf))
    ((hb.comp hf).natAdd (hb.comp hf))
  exact (axis fst).both (axis snd)

private theorem polyValid : Test fun x : PipeLinkInstance × List Coord => valid x.1 x.2 := by
  have hz : PolyRaw fun x : PipeLinkInstance × List Coord => x.2 := snd
  have hi : PolyRaw fun x : PipeLinkInstance × List Coord => x.1 := fst
  have he := polyCyclic hz
  have hv := polyCells hi
  unfold valid respects
  refine (polyWell hi).both ((Test.lt (const 0) (hz.comp PolyRaw.length)).both ?_)
  refine Test.both (Test.all hz ?_) ?_
  · simpa using Test.member (k := id) (a := fun t : (PipeLinkInstance × List Coord) × Coord => t.2)
      (fst.comp hv) (Test.coordEq snd (fst.comp snd))
  refine Test.both (Test.all he (polyAdj (snd.comp fst) (snd.comp snd))) ?_
  refine Test.both (Test.unique (k := segment) he ?_) ?_
  · exact Test.segEq (snd.comp fst) (snd.comp snd) ((fst.comp snd).comp fst)
      ((fst.comp snd).comp snd)
  refine Test.both (Test.all hv ?_) ?_
  · simpa using Test.member (k := id) (a := fun t : (PipeLinkInstance × List Coord) × Coord => t.2)
      (fst.comp hz) (Test.coordEq snd (fst.comp snd))
  refine Test.both (Test.all hv (Test.all (fst.comp hv) ?_)) ?_
  · have hp : PolyRaw fun t : ((PipeLinkInstance × List Coord) × Coord) × Coord =>
        entry t.1.1.1 t.1.2 := polyEntry (fst.comp (fst.comp hi)) (fst.comp snd)
    refine (Test.eq hp (const 0)).neg.implies ((polyAdj (fst.comp snd) snd).implies ?_)
    refine Test.iff ?_ (polyOpens hp (fst.comp snd) snd)
    apply Test.member (k := segment) (fst.comp (fst.comp he))
    exact Test.segEq (snd.comp fst) (snd.comp snd) (fst.comp (fst.comp snd)) (fst.comp snd)
  · apply Test.all (polyCyclic he)
    refine (polyStraight ((snd.comp fst).comp fst) ((snd.comp fst).comp snd)
      ((snd.comp snd).comp snd)).neg.implies (Test.le ?_ (const 1))
    have hc := Test.count (k := id) (l := fun t : (PipeLinkInstance × List Coord) ×
        ((Coord × Coord) × (Coord × Coord)) => t.1.2) (a := fun t => t.2.1.2)
      (fst.comp hz) (Test.coordEq snd (fst.comp ((snd.comp fst).comp snd)))
    simpa using hc

open Classical in
private noncomputable def check (t : PipeLinkInstance × List Coord) : Bool := decide (valid t.1 t.2)

private noncomputable def raw (x w : List Bool) : Bool :=
  (bitDecode (delimit x ++ w)).elim false check

/-- **PIPE LINK belongs to NP.** A circuit can be certified by a list of coordinates whose
encoded length is polynomial in the input length. -/
private theorem pipeLink_mem_NP : pipeLinkDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  classical
  have hb : PolyDecodable PipeLinkInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hz : PolyDecodable (List Coord) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hc : PolyCanonical (PipeLinkInstance × List Coord) :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ PipeLinkFeasible i) ?_ (check := fun i z => check (i, z))
    (R := raw) ?_ hb hz ?_ (Polynomial.X ^ 2 * (2 * (3 * Polynomial.X + 1) + 1)) ?_ ?_
  · intro x
    cases hx : bitDecode (α := PipeLinkInstance) x <;> simp [pipeLinkDec, hx]
  · intro x w i z hx hw
    rw [raw, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hx, hw]
  · intro X W hX hW
    exact (polyPack hX hW).comp (PolyRaw.decodeElim hc (polyDecodable_prod hb hz)
      (show PolyRaw check from polyValid) false)
  · exact fun _ z h => sound z (of_decide_eq_true h)
  · rintro x i hx ⟨hw, v, c, hc', hs⟩
    exact ⟨word c, decide_eq_true (complete hw hc' hs), by simpa using short hx hw hc'⟩

/-! ### A board encoder for exact hitting sets

Columns correspond to sets, with four vertical tracks per set. Each occurrence of a label gives
two horizontal bands. In the first, the tiles record incidence with that label. The second has
no incidences and lets the horizontal line return. Repeated labels give distinct pairs of bands:
selecting a sublist of occurrences is equivalent to selecting a set of labels (`selection_iff`).
Only occurring labels are used, so the number of rows is not controlled by a binary parameter.

Each tile has an 18-cell blank perimeter in rows 3 through 5, columns 4 through 11. Its two
matchings carry a bit across three horizontal tracks. At an incidence, one matching joins the
north terminals in pairs 03 and 12, and the south terminals in pairs 01 and 23. The other
matches north to south in order. Two successive breaks isolate a loop between them. Without
a break, tracks 0 and 2 form a separate loop. With exactly one break the two parts of the
column join the top and bottom borders, respectively. `Side.dense_iff` proves the resulting
equivalence between board feasibility and selection.
-/

private abbrev Sets := List (List ℕ)

-- Four vertical tracks and three horizontal tracks meet the same ring of 18 blanks.
private def tile (hit : Bool) : PipeLinkInstance :=
  [[7, 7, 7, 7, 5, 4, 5, 4, 1, 1, 1, 1],
   [7, 7, 7, 7, 7, 6, 2, 2, 4, 1, 5, 4],
   [7, 7, 7, 7, 7, 5, 2, 2, 2, 4, 7, 7],
   [2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 0],
   [2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0]] ++
  if hit then
    [[2, 2, 2, 3, 7, 7, 7, 7, 7, 7, 7, 6],
     [2, 2, 3, 1, 7, 7, 7, 7, 6, 3, 7, 5],
     [2, 3, 1, 1, 7, 7, 7, 6, 4, 1, 6, 2],
     [3, 1, 1, 1, 6, 2, 2, 4, 7, 1, 1, 6],
     [4, 1, 1, 1, 1, 6, 2, 2, 3, 1, 1, 5],
     [2, 4, 1, 1, 1, 1, 6, 2, 4, 1, 1, 6],
     [2, 2, 4, 1, 1, 1, 1, 6, 3, 1, 1, 5], [2, 2, 2, 4, 1, 1, 1, 1, 1, 1, 1, 6]]
  else
    [[2, 2, 2, 3, 7, 7, 6, 3, 7, 7, 6, 2], [2, 2, 2, 4, 6, 3, 1, 1, 6, 3, 1, 6]] ++
      (List.replicate 3 [[2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 1, 5],
                         [2, 2, 2, 4, 1, 1, 1, 1, 1, 1, 1, 6]]).flatten

private def topL : Sets :=
  [[4, 5], [2, 3], [3, 5]]
private def topR : Sets :=
  [[4, 1, 5], [7, 1, 6], [3, 1, 5]]
private def cap : Sets :=
  [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5],
   [6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7],
   [4, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 6]]
private def botL : Sets :=
  [[4, 6], [2, 4], [3, 6]]
private def botR : Sets :=
  [[4, 1, 6], [7, 1, 5], [3, 1, 6]]
private def cup : Sets :=
  [[3, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 5],
   [5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7],
   [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6]]
private def evenL : Sets :=
  [[4, 7], [3, 7], [4, 7]] ++ List.replicate 10 [2, 2] ++ [[3, 6]]
private def oddL : Sets :=
  [[4, 1], [3, 1], [4, 1], [3, 5]] ++ (List.replicate 5 [[4, 6], [3, 5]]).flatten
private def oddR : Sets :=
  [[7, 5, 2], [7, 6, 2], [7, 5, 2]] ++ List.replicate 10 [2, 2, 2] ++ [[3, 6, 2]]
private def evenR : Sets :=
  [[1, 5, 2], [1, 6, 2], [1, 5, 2], [4, 6, 2]] ++ (List.replicate 5 [[3, 5, 2], [4, 6, 2]]).flatten

private def band (L R : Sets) (tiles : List Sets) : Sets :=
  (List.range L.length).map fun j =>
    L.getD j [] ++ (tiles.flatMap fun t => t.getD j []) ++ R.getD j []

private def pairRows (S : Sets) (x : ℕ) : Sets :=
  band evenL evenR (S.map fun s => tile (decide (x ∈ s))) ++
  band oddL oddR (S.map fun _ => tile false)

private def dense (S : Sets) : PipeLinkInstance :=
  band topL topR (S.map fun _ => cap) ++ S.flatten.flatMap (pairRows S) ++
    band botL botR (S.map fun _ => cup)

private theorem polyBand {ts : α → List Sets} (ht : PolyRaw ts) (L R : Sets) :
    PolyRaw fun x => band L R (ts x) := by
  unfold band
  refine PolyRaw.listMap (const (List.range L.length)) ?_
  refine PolyRaw.append (PolyRaw.append (polyGet (d := ([] : List ℕ)) rfl (const L) snd) ?_)
    (polyGet (d := ([] : List ℕ)) rfl (const R) snd)
  refine PolyRaw.listFlatMap (fst.comp ht) ?_
  exact polyGet (d := ([] : List ℕ)) rfl snd (fst.comp snd)

private theorem polyFixed {S : α → Sets} (hS : PolyRaw S) (t : Sets) :
    PolyRaw fun x => (S x).map fun _ => t := hS.listMap (f := fun _ _ => t) (const t)

private theorem polyRowsPair : PolyRaw fun t : Sets × ℕ => pairRows t.1 t.2 := by
  refine PolyRaw.append (polyBand ?_ _ _) (polyBand (polyFixed fst (tile false)) _ _)
  apply PolyRaw.listMap fst
  have h : Test fun t : (Sets × ℕ) × List ℕ => t.1.2 ∈ t.2 := by
    simpa using Test.member (k := id) (a := fun t : (Sets × ℕ) × List ℕ => t.1.2) snd
      (Test.eq snd (fst.comp (fst.comp snd)))
  have hp : PolyRaw fun t : (Sets × ℕ) × List ℕ => decide (t.1.2 ∈ t.2) :=
    PolyRaw.congr h fun _ => by simp
  refine (hp.ite (const (tile true)) (const (tile false))).congr ?_
  intro t
  split <;> simp_all

private theorem polyDense : PolyRaw dense := by
  unfold dense
  refine PolyRaw.append (PolyRaw.append (polyBand (polyFixed PolyRaw.id cap) topL topR) ?_)
    (polyBand (polyFixed PolyRaw.id cup) botL botR)
  exact PolyRaw.flatten.listFlatMap (f := pairRows) polyRowsPair

private theorem polyWF : Test ExactHittingSet.WellFormed := by
  unfold ExactHittingSet.WellFormed
  apply Test.all snd
  refine Test.both ?_ (Test.all snd (Test.lt snd (fst.comp (fst.comp fst))))
  have h : PolyRaw fun t : ExactHittingSet.ExactHittingSetInstance × List ℕ => t.2 := snd
  simpa using Test.unique (k := id) h (Test.eq snd (fst.comp snd))

open Classical in
private noncomputable def convertBoard (i : ExactHittingSet.ExactHittingSetInstance) : Sets :=
  if ExactHittingSet.WellFormed i then dense i.2 else []

private noncomputable def emit (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim [] convertBoard)

private theorem polyEmit : IsPolyTime emit := by
  have h : PolyRaw convertBoard := by
    refine (PolyRaw.ite polyWF (snd.comp polyDense) (const [])).congr ?_
    intro t
    unfold convertBoard
    split <;> simp_all
  exact (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    h []).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

-- Choosing rows is choosing a sublist, not a set: a label can occur several times.
private def Selection (S : Sets) : Prop :=
  ∃ w, List.Sublist w S.flatten ∧ ∀ s ∈ S, (w.filter (· ∈ s)).length = 1

private theorem selection_iff {a : ExactHittingSet.ExactHittingSetInstance}
    (ha : ExactHittingSet.WellFormed a) :
    Selection a.2 ↔ ExactHittingSet.ExactHittingSetFeasible a := by
  constructor
  · rintro ⟨w, hw, he⟩
    refine ⟨w.toFinset, ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hx⟩ := List.mem_flatten.mp (hw.subset (List.mem_toFinset.mp hx))
      exact (ha s hs).2 _ hx
    · intro s hs
      have h := he s hs
      have hd : (w.filter (· ∈ s)).Nodup := by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
        simp [hx]
      have hp := (List.perm_ext_iff_of_nodup ((ha s hs).1.filter (· ∈ w.toFinset)) hd).mpr
        (fun x => by simp [and_comm])
      exact hp.length_eq.trans h
  · rintro ⟨W, -, hW⟩
    let w := a.2.flatten.dedup.filter (· ∈ W)
    have hw : w.Nodup := (List.nodup_dedup _).filter _
    refine ⟨w, List.filter_sublist.trans (List.dedup_sublist _), fun s hs => ?_⟩
    have hp := (List.perm_ext_iff_of_nodup (hw.filter (· ∈ s)) ((ha s hs).1.filter (· ∈ W))).mpr
      (fun x => by
        simp only [w, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨List.mem_flatten.mpr ⟨s, hs, h.1⟩, h.2⟩, h.1⟩⟩)
    exact hp.length_eq.trans (hW s hs)

private def rowOK (w : ℕ) (l : List ℕ) :=
  l.length = w ∧ (∀ p ∈ l, p ≤ 7) ∧ l.getD 0 0 ∉ [1, 5, 6, 7] ∧ l.getD (w - 1) 0 ∉ [1, 3, 4, 7]

private theorem bandGood {L R : Sets} {ts : List Sets}
    (hl : ∀ l ∈ L, l.length = 2 ∧ (∀ p ∈ l, p ≤ 7) ∧ l.getD 0 0 ∉ [1, 5, 6, 7])
    (hr : ∀ l ∈ R, l.length = 3 ∧ (∀ p ∈ l, p ≤ 7) ∧ l.getD 2 0 ∉ [1, 3, 4, 7])
    (he : R.length = L.length)
    (ht : ∀ t ∈ ts, t.length = L.length ∧ ∀ l ∈ t, l.length = 12 ∧ ∀ p ∈ l, p ≤ 7) :
    ∀ l ∈ band L R ts, rowOK (2 + ts.length * 12 + 3) l := by
  intro l h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hj' := List.mem_range.mp hj
  obtain ⟨h1, h2, h3⟩ := hl (L.getD j []) (by
    rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _)
  obtain ⟨h4, h5, h6⟩ := hr (R.getD j []) (by
    rw [List.getD_eq_getElem _ _ (he.symm ▸ hj')]; exact List.getElem_mem _)
  let mid := ts.flatMap fun t => t.getD j []
  have hb (t) (th : t ∈ ts) : (t.getD j []).length = 12 ∧ ∀ p ∈ t.getD j [], p ≤ 7 :=
    (ht t th).2 _ (by
      rw [List.getD_eq_getElem _ _ ((ht t th).1.symm ▸ hj')]; exact List.getElem_mem _)
  have hm : mid.length = ts.length * 12 := by
    change (ts.flatMap fun t => t.getD j []).length = _
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 12) (fun t th => (hb t th).1)]
    simp
  change rowOK _ (L.getD j [] ++ mid ++ R.getD j [])
  refine ⟨by rw [List.length_append, List.length_append, hm, h1, h4], ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_append, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact h2 p hp
    · obtain ⟨t, th, hp⟩ := List.mem_flatMap.mp hp
      exact (hb t th).2 _ hp
    · exact h5 p hp
  · rw [List.getD_append _ _ _ _ (by rw [List.length_append, h1]; omega),
      List.getD_append _ _ _ _ (by omega)]
    exact h3
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, h1, hm]; omega),
      List.length_append, h1, hm,
      show 2 + ts.length * 12 + 3 - 1 - (2 + ts.length * 12) = 2 by omega]
    exact h6

private theorem denseGood (S : Sets) :
    ∀ l ∈ dense S, rowOK (2 + S.length * 12 + 3) l := by
  have top : ∀ l ∈ band topL topR (S.map fun _ => cap), rowOK (2 + S.length * 12 + 3) l := by
    simpa only [List.length_map] using bandGood (ts := S.map fun _ => cap) (L := topL) (R := topR)
      (by decide) (by decide) rfl (by rw [List.forall_mem_map]; exact fun _ _ => by decide)
  have bot : ∀ l ∈ band botL botR (S.map fun _ => cup), rowOK (2 + S.length * 12 + 3) l := by
    simpa only [List.length_map] using bandGood (ts := S.map fun _ => cup) (L := botL) (R := botR)
      (by decide) (by decide) rfl (by rw [List.forall_mem_map]; exact fun _ _ => by decide)
  have pair (x : ℕ) : ∀ l ∈ pairRows S x, rowOK (2 + S.length * 12 + 3) l := by
    unfold pairRows
    rw [List.forall_mem_append]
    constructor
    · simpa only [List.length_map] using bandGood (ts := S.map fun s => tile (decide (x ∈ s)))
        (L := evenL) (R := evenR) (by decide) (by decide) rfl (by
          rw [List.forall_mem_map]
          intro s _
          cases decide (x ∈ s) <;> decide)
    · simpa only [List.length_map] using bandGood (ts := S.map fun _ => tile false)
        (L := oddL) (R := oddR) (by decide) (by decide) rfl (by
          rw [List.forall_mem_map]; exact fun _ _ => by decide)
  unfold dense
  rw [List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨top, ?_⟩, bot⟩
  intro l h
  obtain ⟨x, -, hl⟩ := List.mem_flatMap.mp h
  exact pair x l hl

private theorem band_row (L R : Sets) (ts : List Sets) (j : ℕ) (h : j < L.length) :
    (band L R ts).getD j [] = L.getD j [] ++ (ts.flatMap fun t => t.getD j []) ++ R.getD j [] := by
  unfold band
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

private theorem wfDense (S : Sets) : WellFormed (dense S) := by
  let a := band topL topR (S.map fun _ => cap)
  let b := S.flatten.flatMap (pairRows S)
  let c := band botL botR (S.map fun _ => cup)
  have ht : a.length = 3 := by simp [a, band]; rfl
  have hb : c.length = 3 := by simp [c, band]; rfl
  have hrow : rows (dense S) = 3 + b.length + 3 := by
    change (a ++ b ++ c).length = _
    rw [List.length_append, List.length_append, ht, hb]
  have hpos : 0 < rows (dense S) := by omega
  have hcol : cols (dense S) = 2 + S.length * 12 + 3 := by
    have hm : (dense S).headD [] ∈ dense S := by
      rw [List.headD_eq_getD, List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem _
    exact (denseGood S _ hm).1
  have hn : ∀ p ∈ (dense S).getD 0 [], p ∉ [2, 3, 6, 7] := by
    change ∀ p ∈ (a ++ b ++ c).getD 0 [], _
    rw [List.getD_append _ _ _ _ (by simp [ht]), List.getD_append _ _ _ _ (by omega)]
    unfold a
    rw [band_row _ _ _ _ (by decide), List.forall_mem_append, List.forall_mem_append]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    intro p hp
    obtain ⟨t, h, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact (by decide : ∀ q ∈ cap.getD 0 [], q ∉ [2, 3, 6, 7]) _ hp
  have hs : ∀ p ∈ (dense S).getD (rows (dense S) - 1) [], p ∉ [2, 4, 5, 7] := by
    rw [hrow]
    change ∀ p ∈ (a ++ b ++ c).getD (3 + b.length + 3 - 1) [], _
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, ht]; omega),
      List.length_append, ht, show 3 + b.length + 3 - 1 - (3 + b.length) = 2 by omega]
    unfold c
    rw [band_row _ _ _ _ (by decide), List.forall_mem_append, List.forall_mem_append]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    intro p hp
    obtain ⟨t, h, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact (by decide : ∀ q ∈ cup.getD 2 [], q ∉ [2, 4, 5, 7]) _ hp
  refine ⟨hpos, by omega, fun l hl => (denseGood S _ hl).1.trans hcol.symm,
    fun l hl => (denseGood S _ hl).2.1, fun x => ?_⟩
  have hm : (dense S).getD x.1 [] ∈ dense S := by
    rw [List.getD_eq_getElem _ _ x.1.isLt]; exact List.getElem_mem _
  have hh := denseGood S _ hm
  have hp : piece (dense S) x ∈ (dense S).getD x.1 [] := by
    unfold piece
    have hlt : x.2.val < ((dense S).getD x.1 []).length := by
      rw [hh.1, ← hcol]; exact x.2.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  refine ⟨fun h => hn _ (h ▸ hp), fun h => hs _ ?_, ?_, ?_⟩
  · rw [show rows (dense S) - 1 = x.1.val by omega]; exact hp
  · intro h; unfold piece; rw [h]; exact hh.2.2.1
  · intro h; unfold piece; rw [show x.2.val = 2 + S.length * 12 + 3 - 1 by omega]
    exact hh.2.2.2

-- This equivalence isolates the geometric obligation without changing the decision problems.
private theorem encoder_iff :
    (IsPolyTime emit ∧ ∀ x, ExactHittingSet.exactHittingSetDec x = pipeLinkDec (emit x)) ↔
      ∀ S : Sets, (∀ s ∈ S, s.Nodup) → (Selection S ↔ PipeLinkFeasible (dense S)) := by
  classical
  have ok (x : List Bool) (a : ExactHittingSet.ExactHittingSetInstance)
      (hx : bitDecode x = some a) (ha : ExactHittingSet.WellFormed a) :
      ExactHittingSet.exactHittingSetDec x = pipeLinkDec (emit x) ↔
        (Selection a.2 ↔ PipeLinkFeasible (dense a.2)) := by
    rw [Bool.eq_iff_iff, selection_iff ha]
    simp only [ExactHittingSet.exactHittingSetDec, hx, decide_eq_true_eq, ha, true_and, emit,
      Option.elim_some, convertBoard, ite_true, pipeLinkDec, bitDecode_bitEncode, wfDense]
  constructor
  · rintro ⟨-, h⟩ S hs
    let a : ExactHittingSet.ExactHittingSetInstance := (S.flatten.sum + 1, S)
    have ha : ExactHittingSet.WellFormed a := fun s hmem =>
      ⟨hs s hmem, fun x hx => Nat.lt_succ_of_le
        (List.le_sum_of_mem (List.mem_flatten.mpr ⟨s, hmem, hx⟩))⟩
    exact (ok _ a (bitDecode_bitEncode a) ha).mp (h _)
  · intro h
    refine ⟨polyEmit, fun x => ?_⟩
    have hn : ¬ WellFormed [] := fun hw => by simpa [rows] using hw.1
    cases hx : bitDecode (α := ExactHittingSet.ExactHittingSetInstance) x with
    | none => simp [emit, hx, ExactHittingSet.exactHittingSetDec, pipeLinkDec, hn]
    | some a =>
      by_cases ha : ExactHittingSet.WellFormed a
      · exact (ok _ _ hx ha).mpr (h _ fun s hs => (ha s hs).1)
      · simp [ExactHittingSet.exactHittingSetDec, hx, ha, emit, convertBoard, pipeLinkDec, hn]

end MetaMathlibExt.Complexity.NPComplete.PipeLink

/-! ### Interface colors

Color each strand constantly with a Boolean value. A nonzero coloring that is zero at all
outer attachment points detects a strand disconnected from those points. The following
lemmas concern the three-track and four-track interfaces, before expanding them to cells.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeLink.Wiring

private abbrev Four := Bool × Bool × Bool × Bool
private abbrev Three := Bool × Bool × Bool

private def black4 : Four := (false, false, false, false)

private def white4 : Four := (true, true, true, true)

private def black3 : Three := (false, false, false)

private def North (u : Four) := u.1 = u.2.2.2 ∧ u.2.1 = u.2.2.1
private def South (u : Four) := u.1 = u.2.1 ∧ u.2.2.1 = u.2.2.2
private def capped (u : Four) := u.1 = u.2.2.1

-- A break pairs north 03 and 12, south 01 and 23. Without one all tracks are straight.
private def Vert (hit : Bool) (v w : Four) : Prop := if hit then North v ∧ South w else v = w

-- Each choice caps a pair on either side and joins the remaining terminals.
private def Horiz (b : Bool) (v w : Three) : Prop :=
  if b then v.1 = v.2.2 ∧ w.2.1 = w.2.2 ∧ v.2.1 = w.1
  else v.2.1 = v.2.2 ∧ w.1 = w.2.2 ∧ v.1 = w.2.1

private def End3 (u : Three) := u.1 = u.2.1

variable {α : Type}

-- The proposition records whether any interface carries a nonzero label.
private def Run (R : Bool → α → α → Prop) (zero : α) : List Bool → α → α → Prop → Prop
  | [], x, y, p => x = y ∧ (p ↔ x ≠ zero)
  | b :: l, x, y, p => ∃ z q, R b x z ∧ Run R zero l z y q ∧ (p ↔ x ≠ zero ∨ q)

private def V := Run Vert black4
private def H := Run Horiz black3

private theorem dark {R : Bool → α → α → Prop} {z : α} (hz : ∀ b, R b z z) (l : List Bool) :
    Run R z l z z False := by
  induction l with
  | nil => simp [Run]
  | cons b l ih => exact ⟨z, False, hz b, ih, by simp⟩

private theorem vfalse (l : List Bool) (x y : Four) (p : Prop) :
    V (false :: l) x y p ↔ V l x y p := by
  have hx {x y : Four} {p : Prop} (h : V l x y p) (hx : x ≠ black4) : p := by
    cases l with
    | nil => exact h.2.mpr hx
    | cons b l => obtain ⟨_, _, _, _, he⟩ := h; exact he.mpr (.inl hx)
  constructor
  · rintro ⟨z, q, h, hq, hp⟩
    change x = z at h
    subst z
    have : p = q := propext (hp.trans (or_iff_right_of_imp (hx hq)))
    exact this.symm ▸ hq
  · intro h
    exact ⟨x, p, rfl, h, (or_iff_right_of_imp (hx h)).symm⟩

private theorem vzero (l : List Bool) (hl : l.count true = 0) (x y : Four) (p : Prop) :
    V l x y p ↔ x = y ∧ (p ↔ x ≠ black4) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | false => rw [vfalse]; exact ih (by simpa using hl)
    | true => simp at hl

private theorem vone (l : List Bool) (hl : l.count true = 1) (x y : Four) (p : Prop) :
    V l x y p ↔ North x ∧ South y ∧ (p ↔ x ≠ black4 ∨ y ≠ black4) := by
  induction l with
  | nil => simp at hl
  | cons b l ih =>
    cases b with
    | false => rw [vfalse]; exact ih (by simpa using hl)
    | true =>
      have h0 : l.count true = 0 := by simpa using hl
      constructor
      · rintro ⟨z, q, ⟨hn, hs⟩, hq, hp⟩
        obtain ⟨rfl, h⟩ := (vzero _ h0 _ _ _).mp hq
        exact ⟨hn, hs, by rwa [h] at hp⟩
      · rintro ⟨hn, hs, hp⟩
        exact ⟨y, y ≠ black4, ⟨hn, hs⟩, (vzero _ h0 _ _ _).mpr ⟨rfl, Iff.rfl⟩, hp⟩

private theorem vfirst (l : List Bool) (hl : 0 < l.count true) (x : Four) (hn : North x) :
    ∃ p, V l x black4 p := by
  induction l with
  | nil => simp at hl
  | cons b l ih =>
    cases b with
    | false =>
      obtain ⟨p, hp⟩ := ih (by simpa using hl)
      exact ⟨_, (vfalse ..).mpr hp⟩
    | true =>
      refine ⟨x ≠ black4 ∨ False, black4, False, ⟨hn, ⟨rfl, rfl⟩⟩, ?_, Iff.rfl⟩
      exact dark (R := Vert) (z := black4)
        (by intro b; cases b <;> simp [Vert, North, South, black4]) _

private theorem vtwo (l : List Bool) (hl : 2 ≤ l.count true) : V l black4 black4 True := by
  induction l with
  | nil => simp at hl
  | cons b l ih =>
    cases b with
    | false => rw [vfalse]; exact ih (by simpa using hl)
    | true =>
      obtain ⟨p, hp⟩ := vfirst l (by simpa using hl) white4 ⟨rfl, rfl⟩
      have hp' : p := by
        cases l with
        | nil => exact hp.2.mpr (by decide)
        | cons b l => obtain ⟨_, _, _, _, he⟩ := hp; exact he.mpr (.inl (by decide))
      exact ⟨white4, p, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, hp, by simp [hp']⟩

private def Pins (v : Four) := capped v ∧ v.2.1 = false ∧ v.2.2.2 = false

-- A hidden color in a capped column exists exactly at zero or multiple breaks.
private theorem vertical_trap (l : List Bool) :
    (∃ x y, Pins x ∧ Pins y ∧ V l x y True) ↔ l.count true ≠ 1 := by
  constructor
  · rintro ⟨x, y, hx, hy, hv⟩ he
    obtain ⟨hn, hs, hp⟩ := (vone _ he _ _ _).mp hv
    simp only [North, South, Pins, capped, black4] at hx hy hn hs hp
    grind
  · intro hn
    by_cases h : l.count true = 0
    · let x : Four := (true, false, true, false)
      exact ⟨x, x, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, (vzero _ h _ _ _).mpr
        ⟨rfl, iff_of_true trivial (by decide)⟩⟩
    · exact ⟨black4, black4, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, vtwo _ (by omega)⟩

private theorem horizontal_const (b : Bool) (l : List Bool) (hu : ∀ d ∈ l, d = b)
    (x y : Three) (p : Prop) (hx : End3 x ∨ (if b then x.2.1 = x.2.2 else x.1 = x.2.2))
    (hy : End3 y) (h : H (b :: l) x y p) :
    x.2.2 = y.2.2 ∧ (p ↔ x.2.2 = true) := by
  induction l generalizing x p with
  | nil =>
    obtain ⟨z, q, hr, hq, hp⟩ := h
    change z = y ∧ (q ↔ z ≠ black3) at hq
    cases b <;>
      simp only [End3, Horiz, Bool.false_eq_true, ite_false, ite_true, black3] at * <;> grind
  | cons a l ih =>
    have he := hu a List.mem_cons_self
    subst a
    obtain ⟨z, q, hr, hq, hp⟩ := h
    have hz : End3 z ∨ (if b then z.2.1 = z.2.2 else z.1 = z.2.2) := by
      cases b <;> simp only [Horiz, Bool.false_eq_true, ite_true, ite_false] at * <;> grind
    obtain ⟨u, r, hnext, -⟩ := id hq
    have heq : x.2.2 = z.2.2 ∧ (x ≠ black3 ↔ x.2.2 = true) := by
      cases b <;>
        simp only [End3, Horiz, Bool.false_eq_true, ite_true, ite_false, black3] at * <;> grind
    have hs := ih (fun d hd => hu d (List.mem_cons_of_mem _ hd)) z q hz hq
    exact ⟨heq.1.trans hs.1, by rw [hp, hs.2, heq.2, heq.1, or_self]⟩

private theorem horizontal_bad (b : Bool) (l : List Bool) (h : ¬ ∀ a ∈ l, a = b) :
    H (b :: l) black3 black3 True := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases he : a = b
    · subst a
      refine ⟨black3, True, ?_, ih (by simpa using h), by simp⟩
      cases b <;> simp [Horiz, black3]
    · let z := if b then (false, true, true) else (true, false, true)
      have hd : H l black3 black3 False := dark (by intro t; cases t <;> simp [Horiz, black3]) _
      refine ⟨z, True, ?_, ⟨black3, False, ?_, hd, ?_⟩, by simp⟩ <;>
        cases a <;> cases b <;> simp_all [Horiz, black3, z]

-- With the two outer ends dark, different phases isolate a pair at their seam.
private theorem horizontal_trap (b : Bool) (l : List Bool) :
    (∃ x y, End3 x ∧ x.2.2 = false ∧ End3 y ∧ y.2.2 = false ∧ H (b :: l) x y True) ↔
      ¬ ∀ a ∈ l, a = b := by
  constructor
  · rintro ⟨x, y, hx, h0, hy, _, hr⟩ he
    exact Bool.false_ne_true (h0.symm.trans ((horizontal_const b l he x y True
      (.inl hx) hy hr).2.mp trivial))
  · exact fun h => ⟨black3, black3, rfl, rfl, rfl, rfl, horizontal_bad b l h⟩

end MetaMathlibExt.Complexity.NPComplete.PipeLink.Wiring

/-! ### Following paired segments

For a fixed pairing at each occupied square the next dart is deterministic. Reversal conjugates
this permutation to its inverse. Its orbit cannot meet the reversed orbit, since a first such
meeting would give either a loop edge or an immediate reversal. Thus one period traces a trail.
If every coloring constant across the pairings is constant on all segments, this trail covers
all of them: color just the segments of the orbit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeLink

open Function

private structure Routing where
  edge : Coord → Coord → Prop
  step : Coord → Coord → Coord → Prop
  finite : Finite {d : Coord × Coord // edge d.1 d.2}
  start : ∃ a b, edge a b
  flip : ∀ {a b}, edge a b → edge b a
  sep : ∀ {a b}, edge a b → a ≠ b
  left : ∀ {a b c}, step a b c → edge a b
  rev : ∀ {a b c}, step a b c → step c b a
  turn : ∀ {a b c}, step a b c → a ≠ c
  next : ∀ {a b}, edge a b → ∃! c, step a b c

namespace Routing

variable (r : Routing)

private def Single := ∀ f : Coord → Coord → Bool,
  (∀ a b, r.edge a b → f a b = f b a) →
  (∀ a b c, r.step a b c → f a b = f b c) →
  ∀ a b x y, r.edge a b → r.edge x y → f a b = f x y

private abbrev Arc := {d : Coord × Coord // r.edge d.1 d.2}

private def back (d : r.Arc) : r.Arc := ⟨d.val.swap, r.flip d.property⟩

private noncomputable def follow (d : r.Arc) : r.Arc :=
  let e := Classical.choose_spec (r.next d.property).exists
  ⟨(d.val.2, _), r.flip (r.left (r.rev e))⟩

private theorem joint (d : r.Arc) : r.step d.val.1 d.val.2 (r.follow d).val.2 :=
  Classical.choose_spec (r.next d.property).exists

private theorem foll_back (d : r.Arc) : r.follow (r.back (r.follow d)) = r.back d := by
  apply Subtype.ext
  exact Prod.ext rfl ((r.next (r.back (r.follow d)).property).unique
    (r.joint _) (r.rev (r.joint d)))

private theorem follow_inj : Injective r.follow := by
  intro a b h
  have e := congrArg (fun d => r.back (r.follow (r.back d))) h
  change r.back (r.follow (r.back (r.follow a))) = r.back (r.follow (r.back (r.follow b))) at e
  rw [r.foll_back, r.foll_back] at e
  exact e

private theorem no_reverse (n : ℕ) (d : r.Arc) : r.follow^[n] d ≠ r.back d := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    match n with
    | 0 => exact fun he => r.sep d.property (congrArg (fun a : r.Arc => a.val.1) he)
    | 1 => exact fun he => r.turn (r.joint d) (congrArg (fun a : r.Arc => a.val.2) he.symm)
    | n + 2 =>
      intro he
      rw [iterate_succ_apply, iterate_succ_apply'] at he
      exact ih n (by omega) (r.follow d) (r.follow_inj (he.trans (r.foll_back d).symm))

private noncomputable def tour (d : r.Arc) : List r.Arc :=
  (List.range (minimalPeriod r.follow d)).map fun j => r.follow^[j] d

private theorem period_pos (d : r.Arc) : 0 < minimalPeriod r.follow d := by
  let _ := r.finite
  exact minimalPeriod_pos_of_mem_periodicPts (r.follow_inj.mem_periodicPts d)

private theorem tour_rotate (d : r.Arc) : (r.tour d).rotate 1 = (r.tour d).map r.follow := by
  let f := fun j : ℕ => r.follow^[j] d
  have hm : f (minimalPeriod r.follow d) = d := iterate_minimalPeriod
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (r.period_pos d).ne'
  rw [hn] at hm
  have hc : r.follow ∘ f = f ∘ Nat.succ := funext fun j => (iterate_succ_apply' _ j _).symm
  change ((List.range _).map f).rotate 1 = ((List.range _).map f).map r.follow
  rw [List.map_map, hc, hn]
  conv => lhs; rw [List.range_succ_eq_map, List.map_cons, List.rotate_cons_succ, List.rotate_zero,
    List.map_map]
  rw [List.range_succ, List.map_append, List.map_singleton]
  change _ = _ ++ [f (n + 1)]
  rw [hm]; rfl

private theorem same_dir (d : r.Arc) (i j : ℕ)
    (h : segment (r.follow^[i] d).val = segment (r.follow^[j] d).val) :
    r.follow^[i] d = r.follow^[j] d := by
  wlog hle : i ≤ j generalizing i j
  · exact (this j i h.symm (by omega)).symm
  rcases Sym2.eq_iff.mp h with e | e
  · exact Subtype.ext (Prod.ext e.1 e.2)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exfalso
    apply r.no_reverse k (r.follow^[i] d)
    rw [← iterate_add_apply, Nat.add_comm]
    exact Subtype.ext (Prod.ext e.2.symm e.1.symm)

private theorem unique_edges (d : r.Arc) :
    ((r.tour d).map fun e => segment e.val).Nodup := by
  rw [tour, List.map_map]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (List.mem_range.mp hi)
    (List.mem_range.mp hj)).mp (r.same_dir d i j h)

private theorem pair_in_tour (d : r.Arc) {a b c : Coord} (hs : r.step a b c) :
    (a, b) ∈ (r.tour d).map Subtype.val → (b, c) ∈ (r.tour d).map Subtype.val := by
  intro h
  obtain ⟨⟨⟨x, y⟩, hxy⟩, ht, hv⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  let e : r.Arc := ⟨(x, y), hxy⟩
  have hm : r.follow e ∈ (r.tour d).rotate 1 := by
    rw [r.tour_rotate]; exact List.mem_map_of_mem ht
  exact List.mem_map.mpr ⟨r.follow e, List.mem_rotate.mp hm,
    Prod.ext rfl ((r.next hxy).unique (r.joint e) hs)⟩

private theorem on_tour (d : r.Arc) (a b : Coord) :
    s(a, b) ∈ ((r.tour d).map Subtype.val).map segment ↔
      (a, b) ∈ (r.tour d).map Subtype.val ∨ (b, a) ∈ (r.tour d).map Subtype.val := by
  generalize (r.tour d).map Subtype.val = l
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hm, e⟩ := List.mem_map.mp h
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl hm
    · exact .inr hm
  · rintro (h | h)
    · exact List.mem_map.mpr ⟨_, h, rfl⟩
    · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩

private theorem cover (d : r.Arc) (h : r.Single) (a b : Coord) :
    s(a, b) ∈ ((r.tour d).map Subtype.val).map segment ↔ r.edge a b := by
  classical
  let f (x y : Coord) := decide (s(x, y) ∈ ((r.tour d).map Subtype.val).map segment)
  have hf : ∀ x y, r.edge x y → f x y = f y x := by
    intro x y _; unfold f; rw [Sym2.eq_swap]
  have follows (x y z : Coord) (hs : r.step x y z) (hm : f x y = true) : f y z = true := by
    simp only [f, decide_eq_true_eq, on_tour] at hm ⊢
    rcases hm with hm | hm
    · exact .inl (r.pair_in_tour d hs hm)
    · obtain ⟨e, he, hv⟩ := List.mem_map.mp hm
      have he' := (List.mem_rotate (n := 1)).mpr he
      rw [r.tour_rotate, List.mem_map] at he'
      obtain ⟨t, ht, rfl⟩ := he'
      have hrev := r.rev (r.joint t)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
      exact .inr (List.mem_map.mpr ⟨t, ht, Prod.ext ((r.next (r.left hrev)).unique hrev hs) rfl⟩)
  have hj : ∀ x y z, r.step x y z → f x y = f y z := by
    intro x y z hs
    refine Bool.eq_iff_iff.mpr ⟨follows _ _ _ hs, fun hyz => ?_⟩
    rw [hf _ _ (r.left hs)]
    exact follows _ _ _ (r.rev hs) ((hf _ _ (r.left (r.rev hs))).trans hyz)
  constructor
  · rw [on_tour]
    rintro (hab | hab)
    · obtain ⟨⟨⟨x, y⟩, hxy⟩, _, e⟩ := List.mem_map.mp hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hxy
    · obtain ⟨⟨⟨x, y⟩, hxy⟩, _, e⟩ := List.mem_map.mp hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact r.flip hxy
  · intro hab
    have hd : d ∈ r.tour d := List.mem_map.mpr ⟨0, List.mem_range.mpr (r.period_pos d), rfl⟩
    apply of_decide_eq_true
    change f a b = true
    rw [h f hf hj _ _ _ _ hab d.property]
    exact decide_eq_true (List.mem_map.mpr ⟨_, List.mem_map_of_mem hd, rfl⟩)

private theorem circuit (h : r.Single) : ∃ z : List Coord, z ≠ [] ∧
    ((cyclic z).map segment).Nodup ∧
    (∀ a b, s(a, b) ∈ (cyclic z).map segment ↔ r.edge a b) ∧
    ∀ d ∈ cyclic (cyclic z), r.step d.1.1 d.1.2 d.2.2 := by
  obtain ⟨a, b, hab⟩ := r.start
  let d : r.Arc := ⟨(a, b), hab⟩
  let z := (r.tour d).map fun e => e.val.1
  have hz : cyclic z = (r.tour d).map Subtype.val := by
    symm
    apply List.zip_of_prod
    · rw [List.map_map]; rfl
    · rw [List.map_map, ← List.map_rotate, r.tour_rotate, List.map_map]; rfl
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · apply List.ne_nil_of_length_pos
    simpa [z, tour] using r.period_pos d
  · rw [hz, List.map_map]; exact r.unique_edges d
  · rw [hz]; exact r.cover d h
  · rw [hz, cyclic, ← List.map_rotate, r.tour_rotate, List.zip_map,
      ← List.map_prod_left_eq_zip, List.forall_mem_map, List.forall_mem_map]
    exact fun e _ => r.joint e

end Routing

private theorem cyclic_fst {α : Type} (l : List α) : (cyclic l).map Prod.fst = l :=
  List.map_fst_zip (by simp)

private theorem cyclic_snd {α : Type} (l : List α) : (cyclic l).map Prod.snd = l.rotate 1 :=
  List.map_snd_zip (by simp)

private theorem along_cycle {α : Type} (l : List α) (f : α → Bool)
    (h : ∀ e ∈ cyclic l, f e.1 = f e.2) : ∃ c, ∀ a ∈ l, f a = c := by
  have he : (l.map f).rotate 1 = l.map f := by
    have hf : (cyclic l).map (f ∘ Prod.fst) = (cyclic l).map (f ∘ Prod.snd) :=
      List.map_inj_left.mpr h
    rw [← List.map_map, ← List.map_map, cyclic_fst, cyclic_snd, List.map_rotate] at hf
    exact hf.symm
  obtain ⟨c, hc⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp he
  refine ⟨c, fun a ha => ?_⟩
  have hm := (List.mem_map_of_mem (f := f) ha)
  rw [hc] at hm
  exact (List.mem_replicate.mp hm).2

private theorem join_middle (z : List Coord) {d : (Coord × Coord) × (Coord × Coord)}
    (h : d ∈ cyclic (cyclic z)) : d.1.2 = d.2.1 := by
  have he : ((cyclic (cyclic z)).map Prod.fst).map Prod.snd =
      ((cyclic (cyclic z)).map Prod.snd).map Prod.fst := by
    rw [cyclic_fst, cyclic_snd, cyclic_snd, List.map_rotate, cyclic_fst]
  rw [List.map_map, List.map_map] at he
  exact List.map_inj_left.mp he d h

private theorem single_of_tour (r : Routing) (z : List Coord)
    (he : ∀ a b, s(a, b) ∈ (cyclic z).map segment ↔ r.edge a b)
    (ht : ∀ d ∈ cyclic (cyclic z), r.step d.1.1 d.1.2 d.2.2) : r.Single := by
  intro f hsym hstep
  have h : ∀ d ∈ cyclic (cyclic z), f d.1.1 d.1.2 = f d.2.1 d.2.2 := by
    intro d hd
    rw [← join_middle z hd]; exact hstep _ _ _ (ht d hd)
  obtain ⟨c, hc⟩ := along_cycle (cyclic z) (fun d => f d.1 d.2) h
  have hall (a b : Coord) (hab : r.edge a b) : f a b = c := by
    obtain ⟨⟨x, y⟩, hm, e⟩ := List.mem_map.mp ((he a b).mpr hab)
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc _ hm
    · exact (hsym _ _ hab).trans (hc _ hm)
  exact fun a b x y ha hx => (hall a b ha).trans (hall x y hx).symm

private def usesEdge (z : List Coord) (v w : Coord) := s(v, w) ∈ (cyclic z).map segment

private theorem incidence_length {l : List (Coord × Coord)} (h : ∀ e ∈ l, e.1 ≠ e.2) (v : Coord) :
    ((l.map segment).filter (fun e => decide (v ∈ e))).length =
      (l.map Prod.fst).count v + (l.map Prod.snd).count v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hne := h a List.mem_cons_self
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.count_cons, List.filter_cons, segment, Sym2.mem_iff,
      decide_eq_true_eq] at *
    by_cases ha : v = a.1
    · subst v
      simp [hne, Ne.symm hne, ht]; omega
    · by_cases hb : v = a.2
      · subst v; simp [ha, Ne.symm ha, ht]; omega
      · simp [ha, Ne.symm ha, hb, Ne.symm hb, ht]

private theorem degree_count {z : List Coord} (hn : ((cyclic z).map segment).Nodup)
    (ha : ∀ e ∈ cyclic z, e.1 ≠ e.2) (v : Coord) (ns : List Coord) (hd : ns.Nodup)
    (he : ∀ w, w ∈ ns ↔ usesEdge z v w) : ns.length = 2 * z.count v := by
  have hin : Function.Injective (fun w : Coord => s(v, w)) := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h | ⟨rfl, rfl⟩
    · exact h.2
    · rfl
  have hp := List.perm_ext_iff_of_nodup (hd.map hin) (hn.filter fun e => decide (v ∈ e))
  have p := hp.mpr (by
    intro e
    rw [List.mem_map, List.mem_filter, decide_eq_true_iff, Sym2.mem_iff_exists]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(he w).mp hw, w, rfl⟩
    · rintro ⟨hm, w, rfl⟩
      exact ⟨w, (he w).mpr hm, rfl⟩)
  have h := p.length_eq
  rw [List.length_map, incidence_length ha, cyclic_fst, cyclic_snd,
    (List.rotate_perm z 1).count_eq, ← two_mul] at h
  exact h

private theorem cyclic_distinct {α β : Type} {l : List α} {f : α → β}
    (hl : 1 < l.length) (hn : (l.map f).Nodup) {d : α × α} (hd : d ∈ cyclic l) :
    f d.1 ≠ f d.2 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hj' : j < l.length := by simpa [cyclic] using hj
  have hk : (j + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hh : j ≠ (j + 1) % l.length := by
    rcases (Nat.succ_le_of_lt hj').eq_or_lt with h | h
    · rw [show j + 1 = l.length from h, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt h]; omega
  have ne : (l.map f)[j]'(by simpa using hj') ≠ (l.map f)[(j+1) % l.length]'(by simpa using hk) :=
    fun h => hh (hn.getElem_inj_iff.mp h)
  simp only [List.getElem_map] at ne
  simpa only [cyclic, List.getElem_zip, List.getElem_rotate] using ne

private theorem no_backtrack {z : List Coord} (hn : ((cyclic z).map segment).Nodup)
    (ha : ∀ e ∈ cyclic z, e.1 ≠ e.2) {d : (Coord × Coord) × (Coord × Coord)}
    (hd : d ∈ cyclic (cyclic z)) : d.1.1 ≠ d.2.2 := by
  have hl : 1 < (cyclic z).length := by
    cases z with
    | nil => simp [cyclic] at hd
    | cons a z =>
      cases z with
      | nil => exact (ha (a, a) (by simp [cyclic]) rfl).elim
      | cons b l => simp [cyclic]
  exact fun e => cyclic_distinct hl hn hd (Sym2.eq_iff.mpr (.inr ⟨e, join_middle z hd⟩))

private theorem cy_mem {α : Type} {l : List α} {d : α × α} (hd : d ∈ cyclic l) :
    d.1 ∈ l ∧ d.2 ∈ l := by
  have h := List.of_mem_zip (a := d.1) (b := d.2) hd
  exact ⟨h.1, List.mem_rotate.mp h.2⟩

private theorem member_of_edge {z : List Coord} {x y : Coord} (h : usesEdge z x y) : x ∈ z := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp h
  rcases Sym2.eq_iff.mp eq with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact (cy_mem he).1
  · exact (cy_mem he).2

private theorem cyclic_first {α : Type} {l : List α} {a : α} (ha : a ∈ l) :
    ∃ b, (a, b) ∈ cyclic l := by
  rw [← cyclic_fst l, List.mem_map] at ha
  obtain ⟨⟨x, y⟩, hm, rfl⟩ := ha
  exact ⟨y, hm⟩

private def Adapted (i : PipeLinkInstance) (r : Routing) : Prop :=
  (∀ a b, r.edge a b → a ∈ cells i ∧ adjacent a b) ∧
  (∀ a ∈ cells i, ∃ b, r.edge a b) ∧
  (∀ a ∈ cells i, ∀ b ∈ cells i, entry i a ≠ 0 → adjacent a b →
    (r.edge a b ↔ opens (entry i a) a b)) ∧
  ∀ v ∈ cells i, ∃ ns : List Coord, ns.Nodup ∧ (∀ a, a ∈ ns ↔ r.edge v a) ∧
    (ns.length = 2 ∨ ns.length = 4) ∧ ∀ a b, a ∈ ns → b ∈ ns → a ≠ b →
      (r.step a v b ↔ ns.length = 2 ∨ straight a v b)

private theorem adapted_steps {i : PipeLinkInstance} (r : Routing) (hr : Adapted i r)
    {z : List Coord} (hn : ((cyclic z).map segment).Nodup)
    (he : ∀ a b, usesEdge z a b ↔ r.edge a b) :
    (∀ d ∈ cyclic (cyclic z), r.step d.1.1 d.1.2 d.2.2) ↔
      ∀ d ∈ cyclic (cyclic z), ¬ straight d.1.1 d.1.2 d.2.2 → z.count d.1.2 ≤ 1 := by
  have hu : ∀ e ∈ cyclic z, r.edge e.1 e.2 :=
    fun e h => (he _ _).mp (List.mem_map.mpr ⟨e, h, rfl⟩)
  have ha := fun e h => r.sep (hu e h)
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  have h1 := r.flip (hu _ (cy_mem hd).1)
  have h2 := hu _ (cy_mem hd).2
  rw [← join_middle z hd] at h2
  obtain ⟨ns, hns, hm, hl, hstep⟩ := hr.2.2.2 _ (hr.1 _ _ h1).1
  have heq := degree_count hn ha d.1.2 ns hns (fun a => (hm a).trans (he _ _).symm)
  rw [hstep _ _ ((hm _).mpr h1) ((hm _).mpr h2) (no_backtrack hn ha hd)]
  by_cases hs : straight d.1.1 d.1.2 d.2.2 <;> simp [hs]
  omega

private theorem feasible_of_single {i : PipeLinkInstance} (hw : WellFormed i)
    (r : Routing) (hr : Adapted i r) (h : r.Single) : PipeLinkFeasible i := by
  obtain ⟨z, hn, hd, hm, hs⟩ := r.circuit h
  have hu : ∀ e ∈ cyclic z, r.edge e.1 e.2 :=
    fun e h => (hm _ _).mp (List.mem_map.mpr ⟨e, h, rfl⟩)
  refine (sound z ⟨hw, List.length_pos_of_ne_nil hn, ?_, ?_, hd, ?_, ?_,
    (adapted_steps r hr hd hm).mp hs⟩).2
  · intro x hx
    obtain ⟨y, hy⟩ := cyclic_first hx
    exact (hr.1 _ _ (hu _ hy)).1
  · exact fun e h => (hr.1 _ _ (hu _ h)).2
  · intro x hx
    obtain ⟨y, hy⟩ := hr.2.1 x hx
    exact member_of_edge ((hm x y).mpr hy)
  · exact fun x hx y hy hp ha => (hm x y).trans (hr.2.2.1 x hx y hy hp ha)

private theorem single_of_solution {i : PipeLinkInstance} {z : List Coord} (h : valid i z)
    (r : Routing) (hr : Adapted i r) (he : ∀ a b, usesEdge z a b ↔ r.edge a b) : r.Single := by
  obtain ⟨hn, -, -, hs⟩ := h.2.2.2.2
  exact single_of_tour r z he ((adapted_steps r hr hn he).mpr hs)

/-! ### Occupied sides and their colors

Each square has four ports. A matching on the occupied ports is forced: with two ports there is
one pair, and with four the opposite ports are paired. A color is assigned only to occupied
ports; for convenience an unoccupied port always has value `false`.
-/

private inductive Side where
  | n | e | s | w
  deriving DecidableEq, Repr

private abbrev Ports := Side → Bool
private abbrev Field := Coord → Ports

namespace Side

private def opp : Side → Side
  | n => s
  | e => w
  | s => n
  | w => e

private theorem opp_opp (d : Side) : d.opp.opp = d := by cases d <;> rfl

private theorem ne_opp (d : Side) : d ≠ d.opp := by cases d <;> decide

private def go (x : Coord) : Side → Coord
  | n => (x.1 - 1, x.2)
  | e => (x.1, x.2 + 1)
  | s => (x.1 + 1, x.2)
  | w => (x.1, x.2 - 1)

private def legal (x : Coord) (d : Side) : Prop := go x d ≠ x

private theorem go_inj {x : Coord} {a b : Side} (ha : legal x a) (hb : legal x b) :
    go x a = go x b ↔ a = b := by
  cases a <;> cases b <;> simp [legal, go, Prod.ext_iff] at * <;> omega

private theorem step_adj {x : Coord} {d : Side} (h : legal x d) : adjacent x (go x d) := by
  obtain ⟨r, c⟩ := x
  cases d <;> simp [legal, go, adjacent] at * <;> omega

private theorem go_opp {x : Coord} {d : Side} (h : legal x d) : go (go x d) d.opp = x := by
  obtain ⟨r, c⟩ := x
  cases d <;> simp [legal, go, opp] at * <;> omega

private theorem dir_of_adj {x y : Coord} (h : adjacent x y) : ∃ d, legal x d ∧ go x d = y := by
  obtain ⟨r, c⟩ := x
  obtain ⟨s', t⟩ := y
  rcases h with ⟨h | h, he⟩ | ⟨h | h, he⟩
  · exact ⟨s, by simp [legal, go], Prod.ext h he⟩
  · refine ⟨n, ?_, ?_⟩ <;> simp only [legal, go, ne_eq, Prod.ext_iff] <;> omega
  · exact ⟨e, by simp [legal, go], Prod.ext he h⟩
  · refine ⟨w, ?_, ?_⟩ <;> simp only [legal, go, ne_eq, Prod.ext_iff] <;> omega

private theorem straight_go {x : Coord} {a b : Side} (ha : legal x a) (hb : legal x b) :
    straight (go x a) x (go x b) ↔ a.opp = b := by
  cases a <;> cases b <;> simp [straight, go, opp, legal, Prod.ext_iff] at * <;> omega

private def allSides : List Side := [n, e, s, w]

private def used (p : Ports) := allSides.filter p

private theorem mem_used (p : Ports) (d : Side) : d ∈ used p ↔ p d = true := by
  cases d <;> simp [used, allSides]

private theorem nodup_used (p : Ports) : (used p).Nodup :=
  (by decide : allSides.Nodup).filter _

private def clue (k : ℕ) : Ports
  | n => decide (k ∈ [2, 3, 6, 7])
  | e => decide (k ∈ [1, 3, 4, 7])
  | s => decide (k ∈ [2, 4, 5, 7])
  | w => decide (k ∈ [1, 5, 6, 7])

private theorem opens_go (k : ℕ) {x : Coord} {d : Side} (h : legal x d) :
    opens k x (go x d) ↔ clue k d = true := by
  cases d <;> simp only [opens, go, legal, ne_eq, Prod.ext_iff, clue, decide_eq_true_eq] at * <;>
    grind

private theorem cells_iff {i : PipeLinkInstance} {x : Coord} :
    x ∈ cells i ↔ x.1 < rows i ∧ x.2 < cols i := by
  rw [in_cells]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v.1.isLt, v.2.isLt⟩
  · rintro ⟨h1, h2⟩; exact ⟨(⟨_, h1⟩, ⟨_, h2⟩), rfl⟩

private def interior (i : PipeLinkInstance) (x : Coord) (d : Side) : Prop :=
  legal x d ∧ go x d ∈ cells i

private theorem clue_inside {i : PipeLinkInstance} (hw : WellFormed i) {x : Coord}
    (hx : x ∈ cells i) (d : Side) (h : clue (entry i x) d = true) : interior i x d := by
  have hi : inside i x := (all_cells (P := inside i)).mpr hw.2.2.2.2 x hx
  rw [cells_iff] at hx
  cases d <;> simp only [clue, inside, decide_eq_true_eq, interior, legal, go, cells_iff,
    ne_eq, Prod.ext_iff] at * <;> grind

private def evenPorts (p : Ports) := (used p).length = 2 ∨ (used p).length = 4

private def pair (p : Ports) (a b : Side) :=
  p a = true ∧ p b = true ∧ a ≠ b ∧ ((used p).length = 2 ∨ a.opp = b)

private theorem pair_symm {p : Ports} {a b : Side} (h : pair p a b) : pair p b a := by
  refine ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2.imp_right ?_⟩
  intro he; rw [← he, opp_opp]

private theorem unique_pair {p : Ports} (hp : evenPorts p) {a : Side} (ha : p a) :
    ∃! b, pair p a b := by
  have hm := (mem_used p a).mpr ha
  rcases hp with h | h
  · obtain ⟨x, y, he⟩ := List.length_eq_two.mp h
    have hn := nodup_used p
    have huv (b) : p b = true ↔ b = x ∨ b = y := by rw [← mem_used, he]; simp
    rw [he] at hm hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.nodup_cons] at hm hn
    simp only [pair, huv, h]
    rcases hm with rfl | rfl
    · exact ⟨y, by grind, fun z hz => by grind⟩
    · exact ⟨x, by grind, fun z hz => by grind⟩
  · have ht : ∀ b ∈ allSides, p b = true := List.length_filter_eq_length_iff.mp h
    exact ⟨a.opp, ⟨ha, ht _ (by cases a <;> decide), ne_opp a, .inr rfl⟩,
      fun b hb => (hb.2.2.2.resolve_left (by omega)).symm⟩

private def Agree (i : PipeLinkInstance) (f : Field) : Prop :=
  ∀ v ∈ cells i, ∀ d, interior i v d → f v d = f (go v d) d.opp

private structure Legal (i : PipeLinkInstance) (m : Field) : Prop where
  wall : ∀ v ∈ cells i, ∀ d, m v d = true → interior i v d
  agree : Agree i m
  even : ∀ v ∈ cells i, evenPorts (m v)
  fixed : ∀ v ∈ cells i, entry i v ≠ 0 → m v = clue (entry i v)

private def Link (i : PipeLinkInstance) (m : Field) (v y : Coord) :=
  v ∈ cells i ∧ ∃ d, m v d = true ∧ go v d = y

variable {i : PipeLinkInstance} {m : Field}

private theorem Legal.symm (h : Legal i m) {x y : Coord} (e : Link i m x y) : Link i m y x := by
  obtain ⟨hx, d, hd, rfl⟩ := e
  have t := h.wall x hx d hd
  exact ⟨t.2, d.opp, (h.agree x hx d t).symm.trans hd, go_opp t.1⟩

private theorem Legal.sep (h : Legal i m) {x y : Coord} (e : Link i m x y) : x ≠ y := by
  obtain ⟨hx, d, hd, rfl⟩ := e
  exact Ne.symm (h.wall x hx d hd).1

private theorem Legal.link_go (h : Legal i m) {x : Coord} (hx : x ∈ cells i) {d : Side}
    (hd : legal x d) : Link i m x (go x d) ↔ m x d = true := by
  constructor
  · rintro ⟨_, a, ha, he⟩
    rwa [← (go_inj (h.wall x hx a ha).1 hd).mp he]
  · exact fun t => ⟨hx, d, t, rfl⟩

private theorem Legal.has_link (h : Legal i m) {x : Coord} (hx : x ∈ cells i) :
    ∃ y, Link i m x y := by
  have hp := h.even _ hx
  obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos (l := used (m x))
    (by unfold evenPorts at hp; omega)
  exact ⟨_, hx, d, (mem_used _ _).mp hd, rfl⟩

private def Join (i : PipeLinkInstance) (m : Field) (x y z : Coord) :=
  y ∈ cells i ∧ ∃ a b, pair (m y) a b ∧ go y a = x ∧ go y b = z

private theorem Legal.partner (h : Legal i m) {x y : Coord} (e : Link i m x y) :
    ∃! z, Join i m x y z := by
  obtain ⟨hy, d, hd, rfl⟩ := h.symm e
  obtain ⟨b, hb, hu⟩ := unique_pair (h.even _ hy) hd
  refine ⟨_, ⟨hy, d, b, hb, rfl, rfl⟩, ?_⟩
  rintro z ⟨_, a, b', hab, ea, rfl⟩
  have eq := (go_inj (h.wall y hy a hab.1).1 (h.wall y hy d hd).1).mp ea
  subst a
  rw [hu b' hab]

private def Legal.route (h : Legal i m) (hw : WellFormed i) : Routing where
  edge := Link i m
  step := Join i m
  finite := by
    change Set.Finite {d : Coord × Coord | Link i m d.1 d.2}
    exact ((cells i).finite_toSet.prod (cells i).finite_toSet).subset
      (fun _ e => ⟨e.1, (h.symm e).1⟩)
  start := ⟨(0, 0), h.has_link (cells_iff.mpr ⟨hw.1, hw.2.1⟩)⟩
  flip := h.symm
  sep := h.sep
  left := by
    rintro x y z ⟨hy, a, b, hp, rfl, _⟩
    exact h.symm ⟨hy, a, hp.1, rfl⟩
  rev := by
    rintro x y z ⟨hy, a, b, hp, rfl, rfl⟩
    exact ⟨hy, b, a, pair_symm hp, rfl, rfl⟩
  turn := by
    rintro x y z ⟨hy, a, b, hp, rfl, rfl⟩ he
    exact hp.2.2.1 ((go_inj (h.wall _ hy a hp.1).1 (h.wall _ hy b hp.2.1).1).mp he)
  next := h.partner

end Side
end MetaMathlibExt.Complexity.NPComplete.PipeLink

namespace MetaMathlibExt.Complexity.NPComplete.PipeLink.Side

variable {i : PipeLinkInstance} {m : Field}

private theorem neighbor_list {v : Coord} {p : Ports} (h : ∀ d, p d = true → legal v d) :
    ((used p).map (go v)).Nodup := by
  apply List.Nodup.map_on _ (nodup_used _)
  intro d hd t he
  exact (go_inj (h _ ((mem_used _ _).mp hd)) (h _ ((mem_used _ _).mp he))).mp

private theorem Legal.adapted (h : Legal i m) (hw : WellFormed i) : Adapted i (h.route hw) := by
  refine ⟨?_, fun _ hx => h.has_link hx, ?_, ?_⟩
  · rintro x y ⟨hx, d, hd, rfl⟩
    exact ⟨hx, step_adj (h.wall x hx d hd).1⟩
  · intro x hx y _ hp ha
    obtain ⟨d, hd, rfl⟩ := dir_of_adj ha
    change Link i m x _ ↔ _
    rw [h.link_go hx hd, opens_go _ hd, h.fixed x hx hp]
  · intro v hv
    have hin := fun d hd => (h.wall v hv d hd).1
    refine ⟨_, neighbor_list hin, ?_, ?_, ?_⟩
    · intro x
      simp only [List.mem_map, mem_used]
      exact ⟨fun he => ⟨hv, he⟩, fun he => he.2⟩
    · rw [List.length_map]; exact h.even v hv
    · intro x y hx hy hne
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      rw [mem_used] at ha hb
      rw [List.length_map, straight_go (hin a ha) (hin b hb)]
      constructor
      · rintro ⟨_, d, t, hp, hd, he⟩
        have hda := (go_inj (hin d hp.1) (hin a ha)).mp hd
        have heb := (go_inj (hin t hp.2.1) (hin b hb)).mp he
        subst d t
        exact hp.2.2.2
      · exact fun h' => ⟨hv, a, b, ⟨ha, hb, mt (congrArg (go v)) hne, h'⟩, rfl, rfl⟩

private def readWord (z : List Coord) : Field := fun v d =>
  decide (s(v, go v d) ∈ (cyclic z).map segment)

private theorem read_iff {v : Coord} {z : List Coord} {d : Side} :
    readWord z v d = true ↔ usesEdge z v (go v d) := decide_eq_true_iff

private theorem edge_data {z : List Coord} (h : valid i z) {x y : Coord} (e : usesEdge z x y) :
    x ∈ cells i ∧ y ∈ cells i ∧ adjacent x y := by
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp e
  have ht := h.2.2.2.1 a ha
  have hu := h.2.2.1 _ (cy_mem ha).1
  have hv := h.2.2.1 _ (cy_mem ha).2
  rcases Sym2.eq_iff.mp ea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv, ht⟩
  · refine ⟨hv, hu, ?_⟩
    unfold adjacent at ht ⊢; omega

private theorem read_inside {z : List Coord} (h : valid i z) (v : Coord) (d : Side)
    (hv : readWord z v d) : interior i v d := by
  obtain ⟨_, he, ha⟩ := edge_data h (read_iff.mp hv)
  exact ⟨by unfold legal; intro e; rw [e] at ha; unfold adjacent at ha; omega, he⟩

private theorem link_read {z : List Coord} (h : valid i z) (x y : Coord) :
    usesEdge z x y ↔ Link i (readWord z) x y := by
  constructor
  · intro e
    obtain ⟨hx, _, ha⟩ := edge_data h e
    obtain ⟨d, _, rfl⟩ := dir_of_adj ha
    exact ⟨hx, d, read_iff.mpr e, rfl⟩
  · rintro ⟨_, d, hd, rfl⟩; exact read_iff.mp hd

private theorem read_legal {z : List Coord} (h : valid i z) : Legal i (readWord z) := by
  refine ⟨fun v _ => read_inside h v, ?_, ?_, ?_⟩
  · intro v _ d hd
    rw [Bool.eq_iff_iff, read_iff, read_iff, go_opp hd.1]
    unfold usesEdge; rw [Sym2.eq_swap]
  · intro v hv
    have hin := fun d hd => (read_inside h v d hd).1
    have hn := neighbor_list hin
    have hmem : ∀ w, w ∈ (used (readWord z v)).map (go v) ↔ usesEdge z v w := by
      intro w
      rw [link_read h]
      simp only [List.mem_map, mem_used, Link, hv, true_and]
    have hne : ∀ e ∈ cyclic z, e.1 ≠ e.2 := by
      intro e he h'
      have ha := h.2.2.2.1 e he
      unfold adjacent at ha
      rw [h'] at ha; omega
    have hdeg := degree_count h.2.2.2.2.1 hne v _ hn hmem
    rw [List.length_map] at hdeg
    have hp := List.count_pos_iff.mpr (h.2.2.2.2.2.1 v hv)
    have hle : (used (readWord z v)).length ≤ 4 := List.length_filter_le _ _
    unfold evenPorts; omega
  · intro v hv hp
    funext d
    rw [Bool.eq_iff_iff, read_iff]
    have hh (hd : interior i v d) : usesEdge z v (go v d) ↔ clue (entry i v) d = true :=
      (h.2.2.2.2.2.2.1 v hv _ hd.2 hp (step_adj hd.1)).trans (opens_go _ hd.1)
    exact ⟨fun e => (hh (read_inside h _ _ (read_iff.mpr e))).mp e,
      fun e => (hh (clue_inside h.1 hv d e)).mpr e⟩

private def dyed (p c : Ports) : Prop :=
  (∀ a, c a = true → p a = true) ∧ ∀ a b, pair p a b → c a = c b

private def Painting (i : PipeLinkInstance) (m c : Field) :=
  Agree i c ∧ ∀ v ∈ cells i, dyed (m v) (c v)

private def Solid (i : PipeLinkInstance) (m : Field) :=
  ∀ c, Painting i m c → c (0, 0) e = false → ∀ v ∈ cells i, ∀ d, c v d = false

private theorem Legal.corner (h : Legal i m) (hw : WellFormed i) : m (0, 0) e := by
  have hm : (0, 0) ∈ cells i := cells_iff.mpr ⟨hw.1, hw.2.1⟩
  have hn : m (0, 0) n ≠ true := fun hn => (h.wall _ hm _ hn).1 rfl
  have hw' : m (0, 0) w ≠ true := fun hw' => (h.wall _ hm _ hw').1 rfl
  have he := h.even _ hm
  by_contra ha
  cases hs : m (0, 0) s <;>
    simp [evenPorts, used, allSides, Bool.eq_false_iff.mpr hn, Bool.eq_false_iff.mpr hw',
      Bool.eq_false_iff.mpr ha, hs] at he

private theorem Legal.solid (h : Legal i m) (hw : WellFormed i) (hu : (h.route hw).Single) :
    Solid i m := by
  classical
  intro c hc h0 x hx d
  by_cases hm : m x d = true
  · let f (v y : Coord) := decide (∃ a, m v a ∧ go v a = y ∧ c v a)
    have he (v) (hv : v ∈ cells i) (a) (ha : m v a) : f v (go v a) = c v a := by
      unfold f
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨b, hb, eq, he⟩
        rwa [← (go_inj (h.wall v hv b hb).1 (h.wall v hv a ha).1).mp eq]
      · exact fun he => ⟨a, ha, rfl, he⟩
    have flip : ∀ v y, Link i m v y → f v y = f y v := by
      rintro v y ⟨hv, a, ha, rfl⟩
      have ht := h.wall v hv a ha
      have hd := (h.agree _ hv a ht).symm.trans ha
      exact (he _ hv a ha).trans ((hc.1 _ hv a ht).trans (by
        have := he _ ht.2 _ hd
        rwa [go_opp ht.1, eq_comm] at this))
    have turn : ∀ x v y, Join i m x v y → f x v = f v y := by
      rintro x v y ⟨hv, a, b, hp, rfl, rfl⟩
      rw [← flip v _ ⟨hv, a, hp.1, rfl⟩, he _ hv _ hp.1, he _ hv _ hp.2.1]
      exact (hc.2 _ hv).2 _ _ hp
    have hfirst : (0, 0) ∈ cells i := cells_iff.mpr ⟨hw.1, hw.2.1⟩
    exact (he x hx d hm).symm.trans ((hu f flip turn _ _ _ _ ⟨hx, d, hm, rfl⟩
      ⟨hfirst, e, h.corner hw, rfl⟩).trans ((he _ hfirst _ (h.corner hw)).trans h0))
  · exact Bool.eq_false_iff.mpr fun he => hm ((hc.2 x hx).1 d he)

private theorem Legal.single (h : Legal i m) (hw : WellFormed i) (hu : Solid i m) :
    (h.route hw).Single := by
  intro f hsym hj
  let root := f (0, 0) (go (0, 0) e)
  let c : Field := fun v d => m v d && decide (f v (go v d) ≠ root)
  have hc : Painting i m c := by
    constructor
    · intro v hv d hd
      dsimp only [c]
      rw [go_opp hd.1, ← h.agree _ hv d hd]
      cases hm : m v d with
      | false => rfl
      | true => rw [hsym _ _ ⟨hv, d, hm, rfl⟩]
    · intro v hv
      refine ⟨fun a ha => ?_, fun a b hp => ?_⟩
      · simp only [c, Bool.and_eq_true] at ha; exact ha.1
      have hh := hj _ _ _ ⟨hv, a, b, hp, rfl, rfl⟩
      have hf := hsym _ _ ⟨hv, a, hp.1, rfl⟩
      simp only [c, hp.1, hp.2.1, hf, hh]
  have he (v y) (e : Link i m v y) : f v y = root := by
    obtain ⟨hv, a, ha, rfl⟩ := e
    have hz := hu c hc (by simp [c, root]) v hv a
    simpa [c, ha] using hz
  exact fun a b x y hab hxy => (he a b hab).trans (he x y hxy).symm

private theorem feasible_iff_solid (hw : WellFormed i) :
    PipeLinkFeasible i ↔ ∃ m, Legal i m ∧ Solid i m := by
  constructor
  · rintro ⟨u, c, hc, hs⟩
    have h := complete hw hc hs
    have hl := read_legal h
    exact ⟨_, hl, hl.solid hw (single_of_solution h _ (hl.adapted hw) (link_read h))⟩
  · rintro ⟨m, hm, hs⟩
    exact feasible_of_single hw _ (hm.adapted hw) (hm.single hw hs)

/-! ### Rectangular patches

Record the colors on all four sides of a patch, together with whether any port in the patch
is marked. Only the internal joins are checked. Two patches compose by identifying the colors
at their common boundary. This works both for occupancy and for colors on occupied ports.
-/

private abbrev Strip := List Bool

private structure Rim where
  top : Strip
  bot : Strip
  left : Strip
  right : Strip
  deriving DecidableEq

private def row (k : ℕ) (f : ℕ → Bool) := (List.range k).map f

private theorem row_eq {k : ℕ} {f g : ℕ → Bool} :
    row k f = row k g ↔ ∀ j < k, f j = g j := by
  simp only [row, List.map_inj_left, List.mem_range]

private theorem row_add (m n : ℕ) (f : ℕ → Bool) :
    row (m + n) f = row m f ++ row n (fun j => f (m + j)) := by
  simp only [row, List.range_add, List.map_append, List.map_map, Function.comp_def]

private def rim (h w : ℕ) (f : Field) : Rim :=
  ⟨row w fun x => f (0, x) .n, row w fun x => f (h - 1, x) .s,
   row h fun y => f (y, 0) .w, row h fun y => f (y, w - 1) .e⟩

private def Fits (h w : ℕ) (f : Field) : Prop :=
  (∀ y < h, ∀ x, x + 1 < w → f (y, x) .e = f (y, x + 1) .w) ∧
  (∀ y, y + 1 < h → ∀ x < w, f (y, x) .s = f (y + 1, x) .n)

private def Holds (h w : ℕ) (P : Coord → Prop) := ∀ y < h, ∀ x < w, P (y, x)

private def Lit (h w : ℕ) (f : Field) := ∃ y < h, ∃ x < w, ∃ d, f (y, x) d = true

private def Across (a b : Rim) : Rim :=
  ⟨a.top ++ b.top, a.bot ++ b.bot, a.left, b.right⟩

private def Below (a b : Rim) : Rim :=
  ⟨a.top, b.bot, a.left ++ b.left, a.right ++ b.right⟩

private abbrev Rule := Coord → Ports → Prop
private abbrev View := Rim → Prop → Prop

private def See (h w : ℕ) (P : Rule) : View := fun a t =>
  ∃ f, Fits h w f ∧ Holds h w (fun x => P x (f x)) ∧ rim h w f = a ∧ (t ↔ Lit h w f)

private def View.across (L R : View) : View := fun a t =>
  ∃ b c p q, L b p ∧ R c q ∧ b.right = c.left ∧ a = Across b c ∧ (t ↔ p ∨ q)

private def View.below (L R : View) : View := fun a t =>
  ∃ b c p q, L b p ∧ R c q ∧ b.bot = c.top ∧ a = Below b c ∧ (t ↔ p ∨ q)

private def shiftX {α : Type} (m : ℕ) (f : Coord → α) := fun v : Coord => f (v.1, m + v.2)
private def shiftY {α : Type} (m : ℕ) (f : Coord → α) := fun v : Coord => f (m + v.1, v.2)

private def Same {α : Type} (h w : ℕ) (f g : Coord → α) := Holds h w fun v => f v = g v

private theorem holds_x {m n h : ℕ} {P : Coord → Prop} :
    Holds h (m + n) P ↔ Holds h m P ∧ Holds h n (shiftX m P) := by
  constructor
  · exact fun hf => ⟨fun y hy x hx => hf y hy x (by omega),
      fun y hy x hx => hf y hy (m + x) (by omega)⟩
  · rintro ⟨hl, hr⟩ y hy x hx
    by_cases he : x < m
    · exact hl y hy x he
    · have hh := hr y hy (x - m) (by omega)
      simpa only [shiftX, Nat.add_sub_of_le (not_lt.mp he)] using hh

private theorem lit_x {m n h : ℕ} {f : Field} :
    Lit h (m + n) f ↔ Lit h m f ∨ Lit h n (shiftX m f) := by
  have h0 (w : ℕ) (a : Field) : ¬ Lit h w a ↔ Holds h w (fun v => ∀ d, a v d ≠ true) := by
    simp [Lit, Holds]
  rw [← not_iff_not, not_or, h0, h0, h0, holds_x]; rfl

private theorem rim_x {h m n : ℕ} (f : Field) (hn : 0 < n) :
    rim h (m + n) f = Across (rim h m f) (rim h n (shiftX m f)) := by
  unfold rim Across
  rw [row_add, row_add, show m + n - 1 = m+(n - 1) by omega]; rfl

private theorem fits_x {m n h : ℕ} {f : Field} (hm : 0 < m) (hn : 0 < n) :
    Fits h (m + n) f ↔ Fits h m f ∧ Fits h n (shiftX m f) ∧
    (rim h m f).right = (rim h n (shiftX m f)).left := by
  simp only [rim, row_eq, Fits, shiftX, Nat.add_zero]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨⟨fun y hy x hx => a y hy x (by omega), fun y hy x hx => b y hy x (by omega)⟩,
      ⟨fun y hy x hx => a y hy (m + x) (by omega), fun y hy x hx => b y hy (m + x) (by omega)⟩, ?_⟩
    intro j hj
    simpa only [Nat.sub_add_cancel hm] using a j hj (m - 1) (by omega)
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, he⟩
    constructor
    · intro y hy x hx
      rcases lt_trichotomy (x + 1) m with hlt | hmid | hgt
      · exact a y hy x hlt
      · simpa only [← hmid, Nat.add_sub_cancel] using he y hy
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ x by omega)
        exact c y hy t (by omega)
    · intro y hy x hx
      by_cases hl : x < m
      · exact b y hy x hl
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hl)
        exact d y hy t (by omega)

private theorem Same.rim_eq {h w : ℕ} {f g : Field} (hs : Same h w f g) (hh : 0 < h) (hw : 0 < w) :
    rim h w f = rim h w g := by
  unfold rim
  congr 1 <;> apply row_eq.mpr <;> intro j hj
  · rw [hs _ hh j hj]
  · rw [hs _ (by omega : h - 1 < h) j hj]
  · rw [hs j hj _ hw]
  · rw [hs j hj _ (by omega : w - 1 < w)]

private theorem Same.fits {h w : ℕ} {f g : Field} (hs : Same h w f g) (hf : Fits h w f) :
    Fits h w g := by
  constructor
  · intro y hy x hx
    rw [← hs y hy x (by omega), ← hs y hy _ hx]; exact hf.1 y hy x hx
  · intro y hy x hx
    rw [← hs y (by omega) x hx, ← hs _ hy x hx]; exact hf.2 y hy x hx

private theorem Same.lit {h w : ℕ} {f g : Field} (hs : Same h w f g) : Lit h w f ↔ Lit h w g := by
  unfold Lit
  exact exists_congr fun y => and_congr_right fun hy => exists_congr fun x =>
    and_congr_right fun hx => by rw [hs y hy x hx]

private theorem see_across {h m n : ℕ} {P L R : Rule} (hh : 0 < h) (hm : 0 < m) (hn : 0 < n)
    (hl : Same h m P L) (hr : Same h n (shiftX m P) R) :
    See h (m + n) P = View.across (See h m L) (See h n R) := by
  funext a t
  apply propext
  constructor
  · rintro ⟨f, hf, hp, rfl, ht⟩
    obtain ⟨fa, fb, fe⟩ := (fits_x hm hn).mp hf
    obtain ⟨pa, pb⟩ := holds_x.mp hp
    refine ⟨_, _, _, _, ⟨f, fa, ?_, rfl, Iff.rfl⟩, ⟨shiftX m f, fb, ?_, rfl, Iff.rfl⟩,
      fe, rim_x f hn, ht.trans lit_x⟩
    · intro y hy x hx; rw [← hl _ hy _ hx]; exact pa _ hy _ hx
    · intro y hy x hx; rw [← hr _ hy _ hx]; exact pb _ hy _ hx
  · rintro ⟨_, _, _, _, ⟨f, hf, hp, rfl, ht⟩, ⟨g, hg, hq, rfl, hu⟩, he, rfl, hv⟩
    let k : Field := fun v => if v.2 < m then f v else g (v.1, v.2 - m)
    have h1 : Same h m f k := by intro y hy x hx; simp [k, hx]
    have h2 : Same h n g (shiftX m k) := by intro y hy x hx; simp [k, shiftX]
    refine ⟨k, (fits_x hm hn).mpr ⟨h1.fits hf, h2.fits hg, ?_⟩, holds_x.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · rwa [← h1.rim_eq hh hm, ← h2.rim_eq hh hn]
    · intro y hy x hx; rw [hl _ hy _ hx, ← h1 _ hy _ hx]; exact hp _ hy _ hx
    · intro y hy x hx
      change shiftX m P (y, x) (shiftX m k (y, x))
      rw [hr _ hy _ hx, ← h2 _ hy _ hx]; exact hq _ hy _ hx
    · rw [rim_x k hn, ← h1.rim_eq hh hm, ← h2.rim_eq hh hn]
    · rwa [lit_x, ← h1.lit, ← h2.lit, ← ht, ← hu]

private theorem holds_y {m n w : ℕ} {P : Coord → Prop} :
    Holds (m + n) w P ↔ Holds m w P ∧ Holds n w (shiftY m P) := by
  constructor
  · exact fun hf => ⟨fun y hy => hf y (by omega), fun y hy => hf (m + y) (by omega)⟩
  · rintro ⟨hl, hr⟩ y hy x hx
    by_cases he : y < m
    · exact hl y he x hx
    · have hh := hr (y - m) (by omega) x hx
      simpa only [shiftY, Nat.add_sub_of_le (not_lt.mp he)] using hh

private theorem lit_y {m n w : ℕ} {f : Field} :
    Lit (m + n) w f ↔ Lit m w f ∨ Lit n w (shiftY m f) := by
  have h0 (h : ℕ) (a : Field) : ¬ Lit h w a ↔ Holds h w (fun v => ∀ d, a v d ≠ true) := by
    simp [Lit, Holds]
  rw [← not_iff_not, not_or, h0, h0, h0, holds_y]; rfl

private theorem rim_y {w m n : ℕ} (f : Field) (hn : 0 < n) :
    rim (m + n) w f = Below (rim m w f) (rim n w (shiftY m f)) := by
  unfold rim Below
  rw [row_add, row_add, show m + n - 1 = m+(n - 1) by omega]; rfl

private theorem fits_y {m n w : ℕ} {f : Field} (hm : 0 < m) (hn : 0 < n) :
    Fits (m + n) w f ↔ Fits m w f ∧ Fits n w (shiftY m f) ∧
    (rim m w f).bot = (rim n w (shiftY m f)).top := by
  simp only [rim, row_eq, Fits, shiftY, Nat.add_zero]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨⟨fun y hy => a y (by omega), fun y hy => b y (by omega)⟩,
      ⟨fun y hy => a (m + y) (by omega), fun y hy => b (m + y) (by omega)⟩, ?_⟩
    intro j hj
    simpa only [Nat.sub_add_cancel hm] using b (m - 1) (by omega) j hj
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, he⟩
    constructor
    · intro y hy
      by_cases hl : y < m
      · exact a y hl
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hl)
        exact c t (by omega)
    · intro y hy x hx
      rcases lt_trichotomy (y + 1) m with hlt | hmid | hgt
      · exact b y hlt x hx
      · simpa only [← hmid, Nat.add_sub_cancel] using he x hx
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ y by omega)
        exact d t (by omega) x hx

private theorem see_below {w m n : ℕ} {P L R : Rule} (hw : 0 < w) (hm : 0 < m) (hn : 0 < n)
    (hl : Same m w P L) (hr : Same n w (shiftY m P) R) :
    See (m + n) w P = View.below (See m w L) (See n w R) := by
  funext a t
  apply propext
  constructor
  · rintro ⟨f, hf, hp, rfl, ht⟩
    obtain ⟨fa, fb, fe⟩ := (fits_y hm hn).mp hf
    obtain ⟨pa, pb⟩ := holds_y.mp hp
    refine ⟨_, _, _, _, ⟨f, fa, ?_, rfl, Iff.rfl⟩, ⟨shiftY m f, fb, ?_, rfl, Iff.rfl⟩,
      fe, rim_y f hn, ht.trans lit_y⟩
    · intro y hy x hx; rw [← hl _ hy _ hx]; exact pa _ hy _ hx
    · intro y hy x hx; rw [← hr _ hy _ hx]; exact pb _ hy _ hx
  · rintro ⟨_, _, _, _, ⟨f, hf, hp, rfl, ht⟩, ⟨g, hg, hq, rfl, hu⟩, he, rfl, hv⟩
    let k : Field := fun v => if v.1 < m then f v else g (v.1 - m, v.2)
    have h1 : Same m w f k := by intro y hy x hx; simp [k, hy]
    have h2 : Same n w g (shiftY m k) := by intro y hy x hx; simp [k, shiftY]
    refine ⟨k, (fits_y hm hn).mpr ⟨h1.fits hf, h2.fits hg, ?_⟩, holds_y.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · rwa [← h1.rim_eq hm hw, ← h2.rim_eq hn hw]
    · intro y hy x hx; rw [hl _ hy _ hx, ← h1 _ hy _ hx]; exact hp _ hy _ hx
    · intro y hy x hx
      change shiftY m P (y, x) (shiftY m k (y, x))
      rw [hr _ hy _ hx, ← h2 _ hy _ hx]; exact hq _ hy _ hx
    · rw [rim_y k hn, ← h1.rim_eq hm hw, ← h2.rim_eq hn hw]
    · rwa [lit_y, ← h1.lit, ← h2.lit, ← ht, ← hu]

private def Fill (a : Coord → ℕ) : Rule := fun v p =>
  evenPorts p ∧ (a v ≠ 0 → p = clue (a v))

-- Pin the east port of the first square to distinguish the exterior strand.
private def Tint (pin : Bool) (f : Field) : Rule := fun v c =>
  dyed (f v) c ∧ (pin = true → v = (0, 0) → c .e = false)

private abbrev Behavior := Rim → View → Prop

private def Patch (h w : ℕ) (pin : Bool) (a : Coord → ℕ) : Behavior := fun b D =>
  ∃ f, Fits h w f ∧ Holds h w (fun x => Fill a x (f x)) ∧ rim h w f = b ∧
    D = See h w (Tint pin f)

private def Behavior.across (L R : Behavior) : Behavior := fun a t =>
  ∃ b c p q, L b p ∧ R c q ∧ b.right = c.left ∧ a = Across b c ∧ t = View.across p q

private def Behavior.below (L R : Behavior) : Behavior := fun a t =>
  ∃ b c p q, L b p ∧ R c q ∧ b.bot = c.top ∧ a = Below b c ∧ t = View.below p q

private theorem patch_across {h m n : ℕ} {P L R : Coord → ℕ} (pin : Bool)
    (hh : 0 < h) (hm : 0 < m) (hn : 0 < n)
    (hl : Same h m P L) (hr : Same h n (shiftX m P) R) :
    Patch h (m + n) pin P = Behavior.across (Patch h m pin L) (Patch h n false R) := by
  funext a t
  apply propext
  have split (k f g : Field) (h1 : Same h m f k) (h2 : Same h n g (shiftX m k)) :
      See h (m + n) (Tint pin k) = View.across (See h m (Tint pin f)) (See h n (Tint false g)) := by
    apply see_across hh hm hn
    · intro y hy x hx; funext c; simp only [Tint, h1 y hy x hx]
    · intro y hy x hx; funext c
      simp [Tint, shiftX, h2 y hy x hx, hm.ne']
  constructor
  · rintro ⟨f, hf, hp, rfl, rfl⟩
    obtain ⟨fa, fb, fe⟩ := (fits_x hm hn).mp hf
    obtain ⟨pa, pb⟩ := holds_x.mp hp
    refine ⟨_, _, _, _, ⟨f, fa, ?_, rfl, rfl⟩, ⟨shiftX m f, fb, ?_, rfl, rfl⟩,
      fe, rim_x f hn, split _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)⟩
    · intro y hy x hx; unfold Fill; rw [← hl _ hy _ hx]; exact pa _ hy _ hx
    · intro y hy x hx; unfold Fill; rw [← hr _ hy _ hx]; exact pb _ hy _ hx
  · rintro ⟨_, _, _, _, ⟨f, hf, hp, rfl, rfl⟩, ⟨g, hg, hq, rfl, rfl⟩, he, rfl, rfl⟩
    let k : Field := fun v => if v.2 < m then f v else g (v.1, v.2 - m)
    have h1 : Same h m f k := by intro y hy x hx; simp [k, hx]
    have h2 : Same h n g (shiftX m k) := by intro y hy x hx; simp [k, shiftX]
    refine ⟨k, (fits_x hm hn).mpr ⟨h1.fits hf, h2.fits hg, ?_⟩, holds_x.mpr ⟨?_, ?_⟩,
      ?_, (split _ _ _ h1 h2).symm⟩
    · rwa [← h1.rim_eq hh hm, ← h2.rim_eq hh hn]
    · intro y hy x hx; unfold Fill; rw [hl _ hy _ hx, ← h1 _ hy _ hx]; exact hp _ hy _ hx
    · intro y hy x hx
      change Fill (shiftX m P) (y, x) (shiftX m k (y, x))
      unfold Fill; rw [hr _ hy _ hx, ← h2 _ hy _ hx]; exact hq _ hy _ hx
    · rw [rim_x k hn, ← h1.rim_eq hh hm, ← h2.rim_eq hh hn]

private theorem patch_below {w m n : ℕ} {P L R : Coord → ℕ} (pin : Bool)
    (hw : 0 < w) (hm : 0 < m) (hn : 0 < n)
    (hl : Same m w P L) (hr : Same n w (shiftY m P) R) :
    Patch (m + n) w pin P = Behavior.below (Patch m w pin L) (Patch n w false R) := by
  funext a t
  apply propext
  have split (k f g : Field) (h1 : Same m w f k) (h2 : Same n w g (shiftY m k)) :
      See (m + n) w (Tint pin k) = View.below (See m w (Tint pin f)) (See n w (Tint false g)) := by
    apply see_below hw hm hn
    · intro y hy x hx; funext c; simp only [Tint, h1 y hy x hx]
    · intro y hy x hx; funext c
      simp [Tint, shiftY, h2 y hy x hx, hm.ne']
  constructor
  · rintro ⟨f, hf, hp, rfl, rfl⟩
    obtain ⟨fa, fb, fe⟩ := (fits_y hm hn).mp hf
    obtain ⟨pa, pb⟩ := holds_y.mp hp
    refine ⟨_, _, _, _, ⟨f, fa, ?_, rfl, rfl⟩, ⟨shiftY m f, fb, ?_, rfl, rfl⟩,
      fe, rim_y f hn, split _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)⟩
    · intro y hy x hx; unfold Fill; rw [← hl _ hy _ hx]; exact pa _ hy _ hx
    · intro y hy x hx; unfold Fill; rw [← hr _ hy _ hx]; exact pb _ hy _ hx
  · rintro ⟨_, _, _, _, ⟨f, hf, hp, rfl, rfl⟩, ⟨g, hg, hq, rfl, rfl⟩, he, rfl, rfl⟩
    let k : Field := fun v => if v.1 < m then f v else g (v.1 - m, v.2)
    have h1 : Same m w f k := by intro y hy x hx; simp [k, hy]
    have h2 : Same n w g (shiftY m k) := by intro y hy x hx; simp [k, shiftY]
    refine ⟨k, (fits_y hm hn).mpr ⟨h1.fits hf, h2.fits hg, ?_⟩, holds_y.mpr ⟨?_, ?_⟩,
      ?_, (split _ _ _ h1 h2).symm⟩
    · rwa [← h1.rim_eq hm hw, ← h2.rim_eq hn hw]
    · intro y hy x hx; unfold Fill; rw [hl _ hy _ hx, ← h1 _ hy _ hx]; exact hp _ hy _ hx
    · intro y hy x hx
      change Fill (shiftY m P) (y, x) (shiftY m k (y, x))
      unfold Fill; rw [hr _ hy _ hx, ← h2 _ hy _ hx]; exact hq _ hy _ hx
    · rw [rim_y k hn, ← h1.rim_eq hm hw, ← h2.rim_eq hn hw]

private def blank (h w : ℕ) : Rim := ⟨row w (fun _ => false), row w (fun _ => false),
    row h (fun _ => false), row h (fun _ => false)⟩

private theorem fits_iff (i : PipeLinkInstance) (f : Field) :
    Fits (rows i) (cols i) f ↔ Agree i f := by
  constructor
  · rintro ⟨a, b⟩ ⟨y, x⟩ hv d hd
    rw [cells_iff] at hv
    obtain ⟨hl, ht⟩ := hd
    rw [cells_iff] at ht
    cases d with
    | n =>
      have hy : 0 < y := Nat.pos_of_ne_zero (by intro h; subst y; exact hl rfl)
      change f (y, x) n = f (y - 1, x) s
      simpa only [Nat.sub_add_cancel hy] using
        (b (y - 1) (by simp [Nat.sub_add_cancel hy, hv.1]) x hv.2).symm
    | w =>
      have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; subst x; exact hl rfl)
      change f (y, x) w = f (y, x - 1) e
      simpa only [Nat.sub_add_cancel hx] using
        (a y hv.1 (x - 1) (by simp [Nat.sub_add_cancel hx, hv.2])).symm
    | s => exact b _ ht.1 _ hv.2
    | e => exact a _ hv.1 _ ht.2
  · intro h
    constructor
    · intro y hy x hx
      exact h (y, x) (cells_iff.mpr ⟨hy, Nat.lt_of_succ_lt hx⟩) e
        ⟨by simp [legal, go], cells_iff.mpr ⟨hy, hx⟩⟩
    · intro y hy x hx
      exact h (y, x) (cells_iff.mpr ⟨Nat.lt_of_succ_lt hy, hx⟩) s
        ⟨by simp [legal, go], cells_iff.mpr ⟨hy, hx⟩⟩

private theorem rim_empty {i : PipeLinkInstance} (hw : WellFormed i) (f : Field) :
    rim (rows i) (cols i) f = blank (rows i) (cols i) ↔
      ∀ v ∈ cells i, ∀ d, f v d = true → interior i v d := by
  simp only [rim, blank, Rim.mk.injEq, row_eq]
  have hr := hw.1
  have hc := hw.2.1
  constructor
  · rintro ⟨hn, hs, hl, he⟩ ⟨y, x⟩ hv d hd
    rw [cells_iff] at hv
    cases d with
    | n =>
      have hy : y ≠ 0 := fun h => by subst y; rw [hn _ hv.2] at hd; contradiction
      simp [interior, cells_iff, legal, go]; omega
    | e =>
      have hx : x ≠ cols i - 1 := fun h => by subst x; rw [he _ hv.1] at hd; contradiction
      simp [interior, cells_iff, legal, go]; omega
    | s =>
      have hy : y ≠ rows i - 1 := fun h => by subst y; rw [hs _ hv.2] at hd; contradiction
      simp [interior, cells_iff, legal, go]; omega
    | w =>
      have hx : x ≠ 0 := fun h => by subst x; rw [hl _ hv.1] at hd; contradiction
      simp [interior, cells_iff, legal, go]; omega
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · exact Bool.eq_false_iff.mpr fun e' => (h _ (cells_iff.mpr ⟨hr, hx⟩) n e').1 rfl
    · refine Bool.eq_false_iff.mpr fun e' => ?_
      have hh := (cells_iff.mp (h (rows i - 1, x) (cells_iff.mpr ⟨by omega, hx⟩) s e').2).1
      simp [go] at hh; omega
    · exact Bool.eq_false_iff.mpr fun e' => (h _ (cells_iff.mpr ⟨hy, hc⟩) w e').1 rfl
    · refine Bool.eq_false_iff.mpr fun e' => ?_
      have hh := (cells_iff.mp (h (y, cols i - 1) (cells_iff.mpr ⟨hy, by omega⟩) e e').2).2
      simp [go] at hh; omega

private theorem holds_iff (i : PipeLinkInstance) (P : Coord → Prop) :
    Holds (rows i) (cols i) P ↔ ∀ x ∈ cells i, P x := by
  simp only [Holds, Prod.forall, cells_iff, and_imp]
  exact ⟨fun h x y hx hy => h x hx y hy, fun h x hx y hy => h x y hx hy⟩

private theorem patch_iff {i : PipeLinkInstance} (hw : WellFormed i) :
    PipeLinkFeasible i ↔ ∃ D, Patch (rows i) (cols i) true (entry i)
      (blank (rows i) (cols i)) D ∧ ¬ D (blank (rows i) (cols i)) True := by
  rw [feasible_iff_solid hw]
  simp only [Patch, fits_iff, holds_iff, rim_empty hw]
  constructor
  · rintro ⟨m, hm, hs⟩
    refine ⟨_, ⟨m, hm.agree, fun v hv => ⟨hm.even v hv, hm.fixed v hv⟩, hm.wall, rfl⟩, ?_⟩
    simp only [See, fits_iff, holds_iff, rim_empty hw]
    rintro ⟨c, hc, ht, _, he⟩
    obtain ⟨y, hy, x, hx, d, hd⟩ := he.mp trivial
    have hcorner := (ht (0, 0) (cells_iff.mpr ⟨hw.1, hw.2.1⟩)).2 rfl rfl
    exact Bool.false_ne_true ((hs c ⟨hc, fun v hv => (ht v hv).1⟩ hcorner
      (y, x) (cells_iff.mpr ⟨hy, hx⟩) d).symm.trans hd)
  · rintro ⟨_, ⟨m, hm, hp, hw', rfl⟩, hn⟩
    simp only [See, fits_iff, holds_iff, rim_empty hw] at hn
    refine ⟨m, ⟨hw', hm, fun v h => (hp v h).1, fun v h => (hp v h).2⟩, ?_⟩
    intro c hc h0 v hv d
    refine Bool.eq_false_iff.mpr fun h => hn ⟨c, hc.1, ?_, ?_, ?_⟩
    · intro a ha
      exact ⟨hc.2 a ha, fun _ e' => e'.symm ▸ h0⟩
    · exact fun x hx t ht => hw' _ hx _ ((hc.2 x hx).1 t ht)
    · exact iff_of_true trivial ⟨v.1, (cells_iff.mp hv).1, v.2, (cells_iff.mp hv).2, d, h⟩

/-! ### Certifying the strands of a filled patch

A certificate labels each occupied port by a strand number and a distance. Labels agree across
seams and within pairs. From every occupied port there must be a step down in distance, possibly
through its mate, or a designated boundary endpoint of its strand. This last check rules out
unaccounted internal circuits. It also suffices to extend any choice of strand colors.
-/

private def InBox (h w : ℕ) (v : Coord) : Prop := v.1 < h ∧ v.2 < w

private def Interior (h w : ℕ) (v : Coord) (d : Side) : Prop :=
  legal v d ∧ InBox h w (go v d)

private def border (h w : ℕ) (v : Coord) (d : Side) : Prop :=
  match d with
  | .n => v.1 = 0
  | .s => v.1 + 1 = h
  | .w => v.2 = 0
  | .e => v.2 + 1 = w

private theorem Fits.along {h w : ℕ} {f : Field} (hf : Fits h w f) {v : Coord}
    (hv : InBox h w v) {d : Side} (hd : Interior h w v d) : f v d = f (go v d) d.opp := by
  obtain ⟨y, x⟩ := v
  obtain ⟨hl, ht⟩ := hd
  cases d with
  | n =>
    have hy : 0 < y := Nat.pos_of_ne_zero (by intro h; subst y; exact hl rfl)
    exact (show f (y - 1, x) s = f (y, x) n from by
      simpa only [Nat.sub_add_cancel hy] using
        hf.2 (y - 1) (by rw [Nat.sub_add_cancel hy]; exact hv.1) x hv.2).symm
  | w =>
    have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; subst x; exact hl rfl)
    exact (show f (y, x - 1) e = f (y, x) .w from by
      simpa only [Nat.sub_add_cancel hx] using
        hf.1 y hv.1 (x - 1) (by rw [Nat.sub_add_cancel hx]; exact hv.2)).symm
  | e => exact hf.1 y hv.1 x ht.2
  | s => exact hf.2 y ht.1 x hv.2

private theorem rim_black {h w : ℕ} {f : Field} (hr : rim h w f = blank h w) {v : Coord}
    (hv : InBox h w v) {d : Side} (hd : border h w v d) : f v d = false := by
  simp only [rim, blank, Rim.mk.injEq, row_eq] at hr
  obtain ⟨y, x⟩ := v
  cases d <;> simp only [border] at hd
  · subst y; exact hr.1 x hv.2
  · rw [← hd] at hr; exact hr.2.2.2 y hv.1
  · rw [← hd] at hr; exact hr.2.1 x hv.2
  · subst x; exact hr.2.2.1 y hv.1

private theorem dark_rim {h w : ℕ} {f : Field} (hh : 0 < h) (hw : 0 < w)
    (ht : ¬ Lit h w f) : rim h w f = blank h w := by
  have hn (a b : ℕ) (ha : a < h) (hb : b < w) (d : Side) : f (a, b) d = false :=
    Bool.eq_false_iff.mpr fun he => ht ⟨a, ha, b, hb, d, he⟩
  simp only [rim, blank, Rim.mk.injEq, row_eq]
  exact ⟨fun x hx => hn _ _ hh hx _, fun x hx => hn _ _ (by omega) hx _,
    fun y hy => hn _ _ hy hw _, fun y hy => hn _ _ hy (by omega) _⟩

private abbrev Labels := Coord → Side → ℕ

private structure Paths where
  id : Labels
  dist : Labels
  root : ℕ → Coord × Side

private def Descends (h w : ℕ) (m : Field) (P : Paths) (v : Coord) (d : Side) :=
  ∃ a ∈ allSides, (a = d ∨ pair (m v) d a) ∧
    ((border h w v a ∧ P.root (P.id v d) = (v, a)) ∨
      (Interior h w v a ∧ P.dist (go v a) a.opp < P.dist v d))

private def Correct (h w : ℕ) (m : Field) (P : Paths) :=
  Holds h w fun v => ∀ d ∈ allSides,
    (P.id v d = 0 ↔ m v d = false) ∧
    (Interior h w v d → P.id v d = P.id (go v d) d.opp) ∧
    (∀ a ∈ allSides, pair (m v) d a → P.id v d = P.id v a) ∧
    (m v d = true → Descends h w m P v d)

private def dye (P : Paths) (g : ℕ → Bool) : Field := fun v d =>
  if P.id v d = 0 then false else g (P.id v d)

private theorem side_mem (d : Side) : d ∈ allSides := by cases d <;> decide

private theorem Holds.atCell {h w} {p : Coord → Prop} (hp : Holds h w p) {v : Coord}
    (hv : InBox h w v) : p v := hp v.1 hv.1 v.2 hv.2

section

variable {h w : ℕ} {P : Paths}

private theorem Correct.fits (H : Correct h w m P) (g : ℕ → Bool) : Fits h w (dye P g) := by
  constructor
  · intro y hy x hx
    have hi : Interior h w (y, x) e := ⟨by simp [legal, go], hy, hx⟩
    have he := (H y hy x (by omega) e (side_mem _)).2.1 hi
    unfold dye; rw [he]; rfl
  · intro y hy x hx
    have hi : Interior h w (y, x) s := ⟨by simp [legal, go], hy, hx⟩
    have he := (H y (by omega) x hx s (side_mem _)).2.1 hi
    unfold dye; rw [he]; rfl

private theorem Correct.dyes (H : Correct h w m P) (g : ℕ → Bool) :
    Holds h w (fun v => dyed (m v) (dye P g v)) := by
  intro y hy x hx
  constructor
  · intro d hd
    by_contra hn
    have he := (H y hy x hx d (side_mem _)).1.mpr (Bool.eq_false_iff.mpr hn)
    simp [dye, he] at hd
  · intro a b hp
    have he := (H y hy x hx a (side_mem _)).2.2.1 b (side_mem _) hp
    unfold dye; rw [he]

private theorem Correct.to_root (H : Correct h w m P) {f : Field} (hf : Fits h w f)
    (hc : Holds h w fun v => dyed (m v) (f v)) {v : Coord} (hv : InBox h w v) {d : Side}
    (hd : m v d = true) : ∃ x a, P.root (P.id v d) = (x, a) ∧ InBox h w x ∧ border h w x a ∧
      f v d = f x a := by
  generalize ht : P.dist v d = k
  induction k using Nat.strong_induction_on generalizing v d with
  | ind k ih =>
    obtain ⟨a, ha, hp, hnext⟩ := ((show Holds h w _ from H).atCell hv d (side_mem _)).2.2.2 hd
    have eq : P.id v d = P.id v a ∧ f v d = f v a ∧ m v a = true := by
      rcases hp with rfl | hp
      · exact ⟨rfl, rfl, hd⟩
      · exact ⟨((show Holds h w _ from H).atCell hv d (side_mem _)).2.2.1 a ha hp,
          (hc.atCell hv).2 d a hp, hp.2.1⟩
    rcases hnext with ⟨hb, he⟩ | ⟨hi, hl⟩
    · exact ⟨v, a, he, hv, hb, eq.2.1⟩
    · have he := ((show Holds h w _ from H).atCell hv a ha).2.1 hi
      have hm : m (go v a) a.opp = true := by
        by_contra hn
        have hz := ((show Holds h w _ from H).atCell hi.2 a.opp (side_mem _)).1.mpr
          (Bool.eq_false_iff.mpr hn)
        have hh := ((show Holds h w _ from H).atCell hv a ha).1.mp (he.trans hz)
        exact Bool.false_ne_true (hh.symm.trans eq.2.2)
      obtain ⟨x, b, hr, hx, hb, hf'⟩ := ih _ (ht ▸ hl) hi.2 hm rfl
      rw [eq.1, he]
      exact ⟨x, b, hr, hx, hb, eq.2.1.trans ((hf.along hv hi).trans hf')⟩

private def PathView (h w : ℕ) (pin : Bool) (P : Paths) : View := fun a t =>
  ∃ g, (pin = true → dye P g (0, 0) e = false) ∧ a = rim h w (dye P g) ∧ (t ↔ a ≠ blank h w)

private theorem Correct.view (H : Correct h w m P) (hh : 0 < h) (hw : 0 < w) (pin : Bool) :
    See h w (Tint pin m) = PathView h w pin P := by
  have flag (f : Field) (hf : Fits h w f) (hc : Holds h w fun v => dyed (m v) (f v)) :
      Lit h w f ↔ rim h w f ≠ blank h w := by
    constructor
    · rintro ⟨y, hy, x, hx, d, hd⟩ he
      obtain ⟨u, a, _, hu, ha, hq⟩ := H.to_root hf hc (v := (y, x)) ⟨hy, hx⟩ ((hc y hy x hx).1 d hd)
      exact Bool.false_ne_true ((rim_black he hu ha).symm.trans (hq.symm.trans hd))
    · exact fun hn => by_contra fun nh => hn (dark_rim hh hw nh)
  funext a t
  apply propext
  constructor
  · rintro ⟨f, hf, ht, rfl, hp⟩
    have hc : Holds h w (fun v => dyed (m v) (f v)) := fun y hy x hx => (ht y hy x hx).1
    let g : ℕ → Bool := fun k => f (P.root k).1 (P.root k).2
    have he : Same h w f (dye P g) := by
      intro y hy x hx
      funext d
      by_cases hd : m (y, x) d = true
      · obtain ⟨u, b, hu, _, _, eq⟩ := H.to_root hf hc (v := (y, x)) ⟨hy, hx⟩ hd
        have hn := mt (H y hy x hx d (side_mem _)).1.mp (by simp [hd] : m (y, x) d ≠ false)
        simp only [dye, ite_eq_right hn, g, hu]; exact eq
      · have hz := (H y hy x hx d (side_mem _)).1.mpr (Bool.eq_false_iff.mpr hd)
        rw [dye, ite_eq_left hz]
        exact Bool.eq_false_iff.mpr fun h => hd ((hc y hy x hx).1 _ h)
    refine ⟨g, ?_, he.rim_eq hh hw, hp.trans (flag f hf hc)⟩
    intro hi
    rw [← he _ hh _ hw]; exact (ht 0 hh 0 hw).2 hi rfl
  · rintro ⟨g, hg, rfl, hp⟩
    refine ⟨dye P g, H.fits g, ?_, rfl, hp.trans (flag _ (H.fits g) (H.dyes g)).symm⟩
    intro y hy x hx
    exact ⟨H.dyes g y hy x hx, fun hi eq => eq.symm ▸ hg hi⟩

end

private instance decBox (h w : ℕ) (v : Coord) : Decidable (InBox h w v) := by
  unfold InBox; infer_instance

private instance decInterior (h w : ℕ) (v : Coord) (d : Side) : Decidable (Interior h w v d) := by
  unfold Interior legal; infer_instance

private instance decBorder (h w : ℕ) (v : Coord) (d : Side) : Decidable (border h w v d) := by
  cases d <;> unfold border <;> infer_instance

private instance decPair (p : Ports) (a b : Side) : Decidable (pair p a b) := by
  unfold pair; infer_instance

private instance decDescends (h w : ℕ) (m : Field) (P : Paths) (v : Coord) (d : Side) :
    Decidable (Descends h w m P v d) := by
  unfold Descends; infer_instance

private instance decCorrect (h w : ℕ) (m : Field) (P : Paths) : Decidable (Correct h w m P) := by
  unfold Correct Holds; infer_instance

-- The hundreds digit identifies a strand, the final two digits give its distance. At a crossing
-- the upper three digits describe the horizontal strand, the lower three the vertical strand.
private def numbered (A : Sets) (roots : List (Coord × Side)) (m : Field) : Paths :=
  let stamp (v : Coord) (d : Side) :=
    let k := entry A v
    if 1000 ≤ k ∧ (d = e ∨ d = .w) then k / 1000 else k % 1000
  ⟨fun v d => if m v d then stamp v d / 100 else 0,
    fun v d => stamp v d % 100, fun i => roots.getD (i - 1) ((0, 0), .n)⟩

private def filled (B : Sets) : Field := fun v => clue (entry B v)


private def tip : Field → Paths :=
  numbered
    [[102, 101],
     [103, 100],
     [104, 105]]
    [((1, 1), .e)]

private def turnR : Field → Paths :=
  numbered
    [[105, 104, 103],
     [100106, 101, 102],
     [107, 108, 109]]
    [((1, 0), .w)]

private def baseL : Field → Paths :=
  numbered
    [[104, 105],
     [103, 100],
     [102, 101]]
    [((1, 1), .e)]

private def baseR : Field → Paths :=
  numbered
    [[107, 108, 109],
     [100106, 101, 102],
     [105, 104, 103]]
    [((1, 0), .w)]

private def upper : Field → Paths :=
  numbered
    [[321, 320, 319, 318, 317, 316, 315, 314, 313, 312, 311, 310],
     [322, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211309],
     [100, 101200, 102, 300, 301, 302, 303, 304, 305, 306, 307, 308]]
    [((2, 0), .s), ((2, 1), .s), ((2, 3), .s)]

private def lower : Field → Paths :=
  numbered
    [[100, 101200, 102, 300, 301, 302, 303, 304, 305, 306, 307, 308],
     [322, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211309],
     [321, 320, 319, 318, 317, 316, 315, 314, 313, 312, 311, 310]]
    [((0, 0), .n), ((0, 1), .n), ((0, 3), .n)]

private def lhsU : Field → Paths :=
  numbered
    [[201, 200126],
     [202, 203125],
     [101, 100124],
     [102, 123],
     [103, 122],
     [104, 121],
     [105, 120],
     [106, 119],
     [107, 118],
     [108, 117],
     [109, 116],
     [110, 115],
     [111, 114],
     [112, 113]]
    [((2, 1), .e), ((0, 1), .e)]

private def lhsD : Field → Paths :=
  numbered
    [[201, 200],
     [202, 203],
     [101, 100],
     [102, 103],
     [105, 104],
     [106, 107],
     [109, 108],
     [110, 111],
     [113, 112],
     [114, 115],
     [117, 116],
     [118, 119],
     [121, 120],
     [122, 123]]
    [((2, 1), .e), ((0, 1), .e)]

private def rhsU : Field → Paths :=
  numbered
    [[200126, 201, 300],
     [203125, 202, 301],
     [100124, 101, 302],
     [123, 102, 303],
     [122, 103, 304],
     [121, 104, 305],
     [120, 105, 306],
     [119, 106, 307],
     [118, 107, 308],
     [117, 108, 309],
     [116, 109, 310],
     [115, 110, 311],
     [114, 111, 312],
     [113, 112, 313]]
    [((2, 0), .w), ((0, 0), .w), ((0, 2), .n)]

private def rhsD : Field → Paths :=
  numbered
    [[200, 201, 300],
     [203, 202, 301],
     [100, 101, 302],
     [103, 102, 303],
     [104, 105, 304],
     [107, 106, 305],
     [108, 109, 306],
     [111, 110, 307],
     [112, 113, 308],
     [115, 114, 309],
     [116, 117, 310],
     [119, 118, 311],
     [120, 121, 312],
     [123, 122, 313]]
    [((2, 0), .w), ((0, 0), .w), ((0, 2), .n)]

private def tile01 : Field → Paths :=
  numbered
    [[514100, 513200, 512300, 511400, 510, 606, 607, 614, 615, 616, 617, 618],
     [600101, 601201, 602301, 603401, 604509, 605, 608, 613, 706, 707, 708, 713],
     [500102, 501202, 502302, 503402, 504508, 505, 609, 612, 705, 702, 701709, 700712],
     [103, 203, 303, 403, 507, 506, 610, 611, 704, 703, 710, 711],
     [104, 204, 304, 404, 439, 438, 437, 436, 435, 434, 433, 432],
     [105, 205, 305, 405, 440, 411, 410, 419, 418, 425, 424, 431],
     [106, 206, 306, 406, 407441, 408412, 409, 420, 421417, 422426, 423, 430],
     [107, 207, 307, 443, 442, 413, 414, 415, 416, 427, 428, 429],
     [108, 208, 308, 444, 445, 446, 447, 448, 449, 450, 451, 452],
     [109, 209, 309, 461, 460, 459, 458, 457, 456, 455, 454, 453],
     [110, 210, 310, 462, 463, 464, 465, 466, 467, 468, 469, 470],
     [111, 211, 311, 479, 478, 477, 476, 475, 474, 473, 472, 471],
     [112, 212, 312, 480, 481, 482, 483, 484, 485, 486, 487, 488],
     [113, 213, 313, 497, 496, 495, 494, 493, 492, 491, 490, 489]]
    [((0, 0), .n), ((0, 1), .n), ((0, 2), .n), ((0, 3), .n),
     ((2, 0), .w), ((1, 0), .w), ((2, 11), .e)]

private def tile00 : Field → Paths :=
  numbered
    [[600100, 601200, 602300, 603400, 604, 511, 510, 714, 715, 716, 717, 718],
     [517101, 516201, 515301, 514401, 513605, 512, 509, 713, 708, 707, 706, 618],
     [500102, 501202, 502302, 503402, 504606, 505, 508, 712, 709, 702, 701705, 700617],
     [103, 203, 303, 403, 607, 506, 507, 711, 710, 703, 704, 616],
     [104, 204, 304, 404, 608, 609, 610, 611, 612, 613, 614, 615],
     [105, 205, 305, 405, 432, 431, 410, 411, 424, 423, 416, 417],
     [106, 206, 306, 406, 407433, 408430, 409, 412, 413425, 414422, 415, 418],
     [107, 207, 307, 435, 434, 429, 428, 427, 426, 421, 420, 419],
     [108, 208, 308, 436, 437, 438, 439, 440, 441, 442, 443, 444],
     [109, 209, 309, 453, 452, 451, 450, 449, 448, 447, 446, 445],
     [110, 210, 310, 454, 455, 456, 457, 458, 459, 460, 461, 462],
     [111, 211, 311, 471, 470, 469, 468, 467, 466, 465, 464, 463],
     [112, 212, 312, 472, 473, 474, 475, 476, 477, 478, 479, 480],
     [113, 213, 313, 489, 488, 487, 486, 485, 484, 483, 482, 481]]
    [((0, 0), .n), ((0, 1), .n), ((0, 2), .n), ((0, 3), .n),
     ((2, 0), .w), ((0, 0), .w), ((2, 11), .e)]

private def tile11 : Field → Paths :=
  numbered
    [[514100, 513200, 512233, 511141, 510, 606, 607, 614, 615, 616, 617, 618],
     [600101, 601201, 602232, 603140, 604509, 605, 608, 613, 706, 707, 708, 713],
     [500102, 501202, 502231, 503139, 504508, 505, 609, 612, 705, 702, 701709, 700712],
     [103, 203, 230, 138, 507, 506, 610, 611, 704, 703, 710, 711],
     [104, 204, 229, 137, 118, 119, 120, 121, 122, 123, 124, 125],
     [105, 205, 228, 136, 117, 313, 314, 217, 218, 419, 420, 126],
     [106, 206, 227, 135, 134116, 133312, 132315, 131216, 130219, 129418, 128421, 127],
     [107, 207, 226, 225, 224115, 223311, 222316, 221215, 220, 417, 416422, 415],
     [108, 208, 209, 210, 211114, 212310, 213317, 214, 425, 424, 423, 414],
     [109, 110, 111, 112, 113, 309, 318, 409, 410426, 411, 412, 413],
     [303, 304, 305, 306, 307, 308, 319, 408, 427, 428, 429, 430],
     [302, 325, 324, 323, 322, 321, 320, 407, 434, 433, 432, 431],
     [301, 326, 401, 402, 403, 404, 405, 406, 435, 436, 437, 438],
     [300, 327, 400, 447, 446, 445, 444, 443, 442, 441, 440, 439]]
    [((0, 0), .n), ((0, 1), .n), ((13, 0), .s), ((13, 2), .s),
     ((2, 0), .w), ((1, 0), .w), ((2, 11), .e)]

private def tile10 : Field → Paths :=
  numbered
    [[600100, 601200, 602300, 603400, 604, 511, 510, 714, 715, 716, 717, 718],
     [517101, 516201, 515301, 514401, 513605, 512, 509, 713, 708, 707, 706, 618],
     [500102, 501202, 502302, 503402, 504606, 505, 508, 712, 709, 702, 701705, 700617],
     [103, 203, 303, 403, 607, 506, 507, 711, 710, 703, 704, 616],
     [104, 204, 304, 404, 608, 609, 610, 611, 612, 613, 614, 615],
     [105, 205, 305, 405, 117, 118, 218, 217, 315, 316, 416, 415],
     [106, 206, 306, 406, 407116, 408119, 409219, 410216, 411314, 412317, 413417, 414],
     [107, 207, 307, 308, 309115, 310120, 311220, 312215, 313, 318, 319418, 320],
     [108, 208, 209, 210, 211114, 212121, 213221, 214, 421, 420, 419, 321],
     [109, 110, 111, 112, 113, 122, 222, 326, 325422, 324, 323, 322],
     [128, 127, 126, 125, 124, 123, 223, 327, 423, 424, 425, 426],
     [129, 229, 228, 227, 226, 225, 224, 328, 430, 429, 428, 427],
     [130, 230, 334, 333, 332, 331, 330, 329, 431, 432, 433, 434],
     [131, 231, 335, 443, 442, 441, 440, 439, 438, 437, 436, 435]]
    [((0, 0), .n), ((0, 1), .n), ((0, 2), .n), ((0, 3), .n),
     ((2, 0), .w), ((0, 0), .w), ((2, 11), .e)]


private def ringRows (b : Bool) : Sets :=
  if b then
    [[2, 2, 2, 2, 3, 6, 3, 6, 3, 6, 3, 6],
     [2, 2, 2, 2, 4, 1, 1, 1, 1, 1, 1, 5],
     [2, 2, 2, 2, 2, 4, 5, 4, 5, 4, 5, 2]]
  else
    [[2, 2, 2, 2, 2, 3, 6, 3, 6, 3, 6, 2],
     [2, 2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 6],
     [2, 2, 2, 2, 4, 5, 4, 5, 4, 5, 4, 5]]

private def switched (a b : Bool) :=
  filled ((tile a).take 3 ++ ringRows b ++ (tile a).drop 6)

private def routes (a b : Bool) :=
  (if a then if b then tile11 else tile10 else if b then tile01 else tile00) (switched a b)

private def White (h w : ℕ) (pin : Bool) (A : Sets) := Patch h w pin (entry A)

private theorem same_view {h w : ℕ} {f g : Field} (hs : Same h w f g) (pin : Bool) :
    See h w (Tint pin f) = See h w (Tint pin g) := by
  have he (a : Field) : Holds h w (fun v => Tint pin f v (a v)) ↔
      Holds h w (fun v => Tint pin g v (a v)) := by
    unfold Holds
    refine forall_congr' fun y => forall_congr' fun hy => forall_congr' fun x =>
      forall_congr' fun hx => ?_
    simp only [Tint, hs y hy x hx]
  funext b p
  simp only [See, he]

private theorem patch_of_fixed {h w : ℕ} {A : Sets} (pin : Bool) (hh : 0 < h) (hw : 0 < w)
    (h1 : Fits h w (filled A))
    (h2 : Holds h w fun v => entry A v ≠ 0 ∧ evenPorts (filled A v))
    {P : Paths} (hp : Correct h w (filled A) P) :
    White h w pin A = fun b D => b = rim h w (filled A) ∧ D = PathView h w pin P := by
  funext b D
  apply propext
  rw [← hp.view hh hw]
  constructor
  · rintro ⟨f, _, hf, rfl, rfl⟩
    have hm : Same h w f (filled A) := fun y hy x hx =>
      (hf _ hy _ hx).2 (h2 _ hy _ hx).1
    exact ⟨hm.rim_eq hh hw, same_view hm pin⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, h1, fun y hy x hx => ⟨(h2 _ hy _ hx).2, fun _ => rfl⟩, rfl, rfl⟩

private def off (k : ℕ) : Strip := List.replicate k false

private def middle (a : Bool) : Strip := [false, a, false]

private def wide (a b c d : Bool) : Strip := a :: b :: c :: d :: off 8

private def tall (a b c : Bool) : Strip := a :: b :: c :: off 11

private def invert (q : Rim) : Rim := ⟨q.bot, q.top, q.left, q.right⟩

private abbrev Palette := ℕ → Bool
private abbrev Pattern := Palette → Rim

private def lights : Palette := fun _ => true

private def ShowRim (h w : ℕ) (pin : Bool) (F : Pattern) : View := fun a t =>
  ∃ g, (pin = true → g 1 = false) ∧ a = F g ∧ (t ↔ a ≠ blank h w)

private def Fixed (h w : ℕ) (pin : Bool) (F : Pattern) : Behavior := fun b D =>
  b = F lights ∧ D = ShowRim h w pin F

private def northWest (g : Palette) : Rim :=
  ⟨off 2, [false, g 1], off 3, middle (g 1)⟩

private def northEast (g : Palette) : Rim :=
  ⟨off 3, [false, false, g 1], middle (g 1), off 3⟩

private def header (g : Palette) : Rim :=
  ⟨off 12, wide (g 1) (g 2) (g 1) (g 3), middle (g 3), middle (g 2)⟩

private def westUp (g : Palette) : Rim :=
  ⟨[false, g 1], off 2, off 14, tall (g 2) (g 2) (g 1)⟩

private def eastUp (g : Palette) : Rim :=
  ⟨[g 1, false, g 3], [false, false, g 3], tall (g 2) (g 2) (g 1), off 14⟩

private def switchForm (a b : Bool) (g : Palette) : Rim :=
  let thru := wide (g 1) (g 2) (g 3) (g 4)
  ⟨if a && b then wide (g 1) (g 2) (g 2) (g 1) else thru,
   if a && b then wide (g 3) (g 3) (g 4) (g 4) else thru,
   if b then tall (g 5) (g 6) (g 5) else tall (g 6) (g 5) (g 5),
   if b then tall (g 6) (g 7) (g 7) else tall (g 7) (g 6) (g 7)⟩

private theorem fixed_of_cert {h w : ℕ} {A : Sets} {P : Paths} {F : Pattern} {pin : Bool}
    (hh : 0 < h) (hw : 0 < w) (h1 : Fits h w (filled A))
    (h2 : Holds h w fun v => entry A v ≠ 0 ∧ evenPorts (filled A v))
    (hp : Correct h w (filled A) P) (hb : rim h w (filled A) = F lights)
    (he : ∀ g, rim h w (dye P g) = F g)
    (hi : pin = true → ∀ g, dye P g (0, 0) e = g 1) :
    White h w pin A = Fixed h w pin F := by
  rw [patch_of_fixed pin hh hw h1 h2 hp, hb]
  have hv : PathView h w pin P = ShowRim h w pin F := by
    funext a t
    apply propext
    unfold PathView ShowRim
    refine exists_congr fun g => ?_
    rw [he]
    exact and_congr_left' (forall_congr' fun ht => by rw [hi ht])
  rw [hv]; rfl

private instance decFits (h w : ℕ) (f : Field) : Decidable (Fits h w f) :=
  decidable_of_iff ((∀ y < h, ∀ x < w - 1, f (y, x) .e = f (y, x + 1) .w) ∧
    (∀ y < h - 1, ∀ x < w, f (y, x) .s = f (y + 1, x) .n)) (by
      simp only [Fits, Nat.lt_sub_iff_add_lt])

private instance decFill (h w : ℕ) (A : Sets) :
    Decidable (Holds h w fun v => entry A v ≠ 0 ∧ evenPorts (filled A v)) := by
  unfold Holds evenPorts; infer_instance


-- Each check follows all occupied ports, including the two independent strands of a cross.
private theorem topL_pattern : White 3 2 true topL = Fixed 3 2 true northWest := by
  apply fixed_of_cert (P := tip (filled topL)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro _ g; rfl

private theorem topR_pattern : White 3 3 false topR = Fixed 3 3 false northEast := by
  apply fixed_of_cert (P := turnR (filled topR)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem botL_pattern : White 3 2 false botL = Fixed 3 2 false (invert ∘ northWest) := by
  apply fixed_of_cert (P := baseL (filled botL)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem botR_pattern : White 3 3 false botR = Fixed 3 3 false (invert ∘ northEast) := by
  apply fixed_of_cert (P := baseR (filled botR)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem cap_pattern : White 3 12 false cap = Fixed 3 12 false header := by
  apply fixed_of_cert (P := upper (filled cap)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem cup_pattern : White 3 12 false cup = Fixed 3 12 false (invert ∘ header) := by
  apply fixed_of_cert (P := lower (filled cup)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem evenL_pattern : White 14 2 false evenL = Fixed 14 2 false westUp := by
  apply fixed_of_cert (P := lhsU (filled evenL)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem oddL_pattern : White 14 2 false oddL = Fixed 14 2 false (invert ∘ westUp) := by
  apply fixed_of_cert (P := lhsD (filled oddL)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem oddR_pattern : White 14 3 false oddR = Fixed 14 3 false eastUp := by
  apply fixed_of_cert (P := rhsU (filled oddR)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private theorem evenR_pattern : White 14 3 false evenR = Fixed 14 3 false (invert ∘ eastUp) := by
  apply fixed_of_cert (P := rhsD (filled evenR)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by rfl) (by intro g; rfl)
  intro he; contradiction

private instance decSw (h w : ℕ) (A : Sets) (m : Field) :
    Decidable (Holds h w fun v => Fill (entry A) v (m v)) := by
  unfold Holds Fill evenPorts
  have decEq (p q : Ports) : Decidable (p = q) :=
    decidable_of_iff (∀ d ∈ allSides, p d = q d) ⟨fun h => funext fun d => h d (side_mem d),
      by rintro rfl; simp⟩
  let _ : DecidableEq Ports := decEq
  infer_instance

private def fullV := wide true true true true
private def fullH := tall true true true

private def fullRim : Rim := ⟨fullV, fullV, fullH, fullH⟩

private theorem switched_fits (a b : Bool) : Fits 14 12 (switched a b) := by
  cases a <;> cases b <;> decide +kernel

private theorem switched_holds (a b : Bool) :
    Holds 14 12 (fun v => Fill (entry (tile a)) v (switched a b v)) := by
  cases a <;> cases b <;> decide +kernel

private theorem switched_rim (a b : Bool) : rim 14 12 (switched a b) = fullRim := by
  cases a <;> cases b <;> rfl

set_option maxHeartbeats 5000000 in
-- The kernel reduces the distance checks at all four ports of 672 squares.
private theorem switched_correct (a b : Bool) : Correct 14 12 (switched a b) (routes a b) := by
  cases a <;> cases b <;> decide +kernel

private theorem switched_view (a b : Bool) :
    See 14 12 (Tint false (switched a b)) = ShowRim 14 12 false (switchForm a b) := by
  rw [(switched_correct a b).view (by decide) (by decide)]
  have he (g : Palette) : rim 14 12 (dye (routes a b) g) = switchForm a b g := by
    cases a <;> cases b <;> rfl
  funext r t
  simp only [PathView, ShowRim, he, Bool.false_eq_true, false_implies, true_and]

-- Occupancy has even parity, so agreement on three ports implies agreement on all four.
private theorem last_port {a b : Ports} (ha : evenPorts a) (hb : evenPorts b) (d : Side)
    (he : ∀ t, t ≠ d → a t = b t) : a = b := by
  have parity (p : Ports) (hp : evenPorts p) : ((p n ^^ p e) ^^ p s) = p w := by
    unfold evenPorts used allSides at hp
    cases h₁ : p n <;> cases h₂ : p e <;> cases h₃ : p s <;> cases h₄ : p w <;>
      simp [h₁, h₂, h₃, h₄] at hp ⊢
  have h1 := parity a ha
  have h2 := parity b hb
  funext t
  by_cases h : t = d
  · subst t
    cases d with
    | n =>
      have eq : ∀ x y b c : Bool, (x ^^ b ^^ c) = (y ^^ b ^^ c) → x = y := by decide
      apply eq _ _ (a e) (a s)
      rw [h1, he e (by decide), he s (by decide), he w (by decide), h2]
    | e =>
      have eq : ∀ x y a c : Bool, (a ^^ x ^^ c) = (a ^^ y ^^ c) → x = y := by decide
      apply eq _ _ (a n) (a s)
      rw [h1, he n (by decide), he s (by decide), he w (by decide), h2]
    | s =>
      have eq : ∀ x y a : Bool, (a ^^ x) = (a ^^ y) → x = y := by decide
      apply eq _ _ (a n ^^ a e)
      rw [h1, he n (by decide), he e (by decide), he w (by decide), h2]
    | w => rw [← h1, ← h2, he n (by decide), he e (by decide), he s (by decide)]
  · exact he t h

-- Order the blanks around their perimeter, starting immediately after the reference edge.
private def depth (v : Coord) : ℕ :=
  if v.1 = 3 then v.2 - 4
  else if v.1 = 4 ∧ v.2 = 11 then 8
  else if v.1 = 5 then 9 + (11 - v.2)
  else 17

private def KnownPort (a : Bool) (v : Coord) (t : Side) :=
  (v = (3, 4) ∧ t = e) ∨ (v = (3, 5) ∧ t = .w) ∨
  (v.2 = 11 ∧ t = e) ∨ (Interior 14 12 v t ∧
    (entry (tile a) (go v t) ≠ 0 ∨ depth (go v t) < depth v))

private instance decKnown (a : Bool) (v : Coord) (t : Side) : Decidable (KnownPort a v t) := by
  unfold KnownPort; infer_instance

private theorem three_known (a : Bool) : Holds 14 12 fun v => entry (tile a) v = 0 →
    ∃ d ∈ allSides, ∀ t ∈ allSides, t ≠ d → KnownPort a v t := by
  unfold Holds
  cases a <;> decide +kernel

private theorem tile_unique {f : Field} {a : Bool} (h : Fits 14 12 f)
    (hf : Holds 14 12 fun v => Fill (entry (tile a)) v (f v))
    (hr : (rim 14 12 f).right = fullH) : Same 14 12 f (switched a (f (3, 4) e)) := by
  let b := f (3, 4) e
  let g := switched a b
  have hg : Holds 14 12 fun v => Fill (entry (tile a)) v (g v) := switched_holds a b
  have hfit : Fits 14 12 g := switched_fits a b
  have fixed (v) (hv : InBox 14 12 v) (hn : entry (tile a) v ≠ 0) : f v = g v :=
    ((hf.atCell hv).2 hn).trans ((hg.atCell hv).2 hn).symm
  have head : f (3, 4) e = g (3, 4) e := by
    change b = switched a b (3, 4) e
    generalize b = z
    cases a <;> cases z <;> rfl
  have edge : ∀ y < 14, f (y, 11) e = g (y, 11) e := by
    have he : (rim 14 12 f).right = (rim 14 12 g).right := hr.trans
      (congrArg Rim.right (switched_rim a b)).symm
    exact row_eq.mp he
  have all (v) (hv : InBox 14 12 v) : f v = g v := by
    generalize hh : depth v = k
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hn : entry (tile a) v = 0
      · obtain ⟨d, _, hd⟩ := (show Holds 14 12 _ from three_known a).atCell hv hn
        apply last_port (hf.atCell hv).1 (hg.atCell hv).1 d
        intro t ht
        rcases hd t (side_mem _) ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨he, rfl⟩ | ⟨hi, hn'⟩
        · exact head
        · exact (h.1 3 (by decide) 4 (by decide)).symm.trans
            (head.trans (hfit.1 3 (by decide) 4 (by decide)))
        · rw [show v = (v.1, 11) from Prod.ext rfl he]; exact edge _ hv.1
        · rw [h.along hv hi, hfit.along hv hi]
          rcases hn' with hx | hx
          · rw [fixed _ hi.2 hx]
          · rw [ih _ (hh ▸ hx) _ hi.2 rfl]
      · exact fixed _ hv hn
  exact fun y hy x hx => all (y, x) ⟨hy, hx⟩

private theorem variable_patch (a : Bool) (r : Rim) (D : View) (hr : r.right = fullH) :
    White 14 12 false (tile a) r D ↔
      r = fullRim ∧ ∃ b, D = ShowRim 14 12 false (switchForm a b) := by
  constructor
  · rintro ⟨f, h, hf, rfl, rfl⟩
    have he := tile_unique h hf hr
    exact ⟨(he.rim_eq (by decide) (by decide)).trans (switched_rim _ _),
      _, (same_view he _).trans (switched_view _ _)⟩
  · rintro ⟨rfl, b, rfl⟩
    exact ⟨_, switched_fits a b, switched_holds a b, switched_rim a b, (switched_view a b).symm⟩

/-! ### Assembling the matrix

Each row of tiles is a right-associated horizontal composition. This order lets the fixed
west boundary of a suffix determine the last blank's east port in the preceding tile.
-/

private def trailRows (h : ℕ) (ts : List Sets) (R : Sets) :=
  (List.range h).map fun j => (ts.flatMap fun t => t.getD j []) ++ R.getD j []

private theorem get_trail {h y : ℕ} (hy : y < h) (ts : List Sets) (R : Sets) :
    (trailRows h ts R).getD y [] = (ts.flatMap fun t => t.getD y []) ++ R.getD y [] := by
  unfold trailRows
  rw [List.getD_eq_getElem _ _ (by simpa using hy), List.getElem_map, List.getElem_range]

private theorem matrix_head {h w k : ℕ} (pin : Bool) (A B R : Sets) (p : 0 < h)
    (q : 0 < w) (r : 0 < k) (he : ∀ j < h, (A.getD j []).length = w)
    (hb : ∀ j < h, B.getD j [] = A.getD j [] ++ R.getD j []) :
    White h (w + k) pin B = Behavior.across (White h w pin A) (White h k false R) := by
  apply patch_across pin p q r
  · intro j hj x hx
    unfold entry
    rw [hb j hj, List.getD_append _ _ _ _ ((he _ hj).symm ▸ hx)]
  · intro j hj x hx
    simp only [shiftX, entry, hb j hj]
    rw [List.getD_append_right _ _ _ _ (by rw [he _ hj]; omega), he _ hj, Nat.add_sub_cancel_left]

private theorem matrix_band {L R : Sets} {h w k : ℕ} (pin : Bool) (ts : List Sets)
    (lh : L.length = h) (p : 0 < h) (q : 0 < w) (r : 0 < k)
    (he : ∀ j < h, (L.getD j []).length = w) :
    White h (w + k) pin (band L R ts) =
      Behavior.across (White h w pin L) (White h k false (trailRows h ts R)) := by
  apply matrix_head _ _ _ _ p q r he
  intro j hj
  rw [band_row _ _ _ _ (lh.symm ▸ hj), get_trail hj, List.append_assoc]

private theorem matrix_cons {A R : Sets} {h w k : ℕ} (ts : List Sets)
    (p : 0 < h) (q : 0 < w) (r : 0 < k) (he : ∀ j < h, (A.getD j []).length = w) :
    White h (w + k) false (trailRows h (A :: ts) R) =
      Behavior.across (White h w false A) (White h k false (trailRows h ts R)) := by
  apply matrix_head _ _ _ _ p q r he
  intro j hj
  rw [get_trail hj, get_trail hj, List.flatMap_cons, List.append_assoc]

private theorem trail_nil {R : Sets} {h : ℕ} (hr : R.length = h) : trailRows h [] R = R := by
  apply List.ext_getElem
  · simp [trailRows, hr]
  · intro j hj hk
    have ht : j < h := hr ▸ hk
    rw [← List.getD_eq_getElem _ [] hj, get_trail ht, List.getD_eq_getElem _ [] hk]
    rfl

private theorem matrix_append {A : Sets} {h k w : ℕ} (pin : Bool) (B : Sets)
    (lh : A.length = h) (p : 0 < h) (q : 0 < k) (r : 0 < w) :
    White (h + k) w pin (A ++ B) = Behavior.below (White h w pin A) (White k w false B) := by
  apply patch_below pin r p q
  · intro j hj x hx
    unfold entry
    rw [List.getD_append _ _ _ _ (lh.symm ▸ hj)]
  · intro j hj x hx
    simp only [shiftY, entry]
    rw [List.getD_append_right _ _ _ _ (by rw [lh]; omega), lh, Nat.add_sub_cancel_left]

/-! ### Reading the boundary colors of a tile -/

open Wiring

private def row3 (x : Three) := tall x.1 x.2.1 x.2.2
private def row4 (x : Four) := wide x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem inj3 : Function.Injective row3 := by
  rintro ⟨a, b, c⟩ ⟨d, i, j⟩
  simp [row3, tall]

private theorem inj4 : Function.Injective row4 := by
  rintro ⟨a, b, c, d⟩ ⟨i, j, k, l⟩
  simp [row4, wide]

private def blockRim (x y : Four) (u v : Three) : Rim := ⟨row4 x, row4 y, row3 u, row3 v⟩

private theorem block_lit (x y : Four) (u v : Three) :
    blockRim x y u v ≠ blank 14 12 ↔ x ≠ black4 ∨ y ≠ black4 ∨ u ≠ black3 ∨ v ≠ black3 := by
  change blockRim x y u v ≠ blockRim black4 black4 black3 black3 ↔ _
  simp only [blockRim, ne_eq, Rim.mk.injEq, inj3.eq_iff, inj4.eq_iff]
  tauto

private def TileView (a b : Bool) := ShowRim 14 12 false (switchForm a b)

private theorem tile_colors (a b : Bool) (r : Rim) (p : Prop) :
    TileView a b r p ↔ ∃ x y u v, Vert (a && b) x y ∧ Horiz b u v ∧ r = blockRim x y u v ∧
      (p ↔ x ≠ black4 ∨ y ≠ black4 ∨ u ≠ black3 ∨ v ≠ black3) := by
  constructor
  · rintro ⟨g, -, rfl, hp⟩
    let x : Four := if a && b then (g 1, g 2, g 2, g 1) else (g 1, g 2, g 3, g 4)
    let y : Four := if a && b then (g 3, g 3, g 4, g 4) else x
    let u : Three := if b then (g 5, g 6, g 5) else (g 6, g 5, g 5)
    let v : Three := if b then (g 6, g 7, g 7) else (g 7, g 6, g 7)
    have h : switchForm a b g = blockRim x y u v := by cases a <;> cases b <;> rfl
    refine ⟨x, y, u, v, ?_, ?_, h, hp.trans (by rw [h, block_lit])⟩
    · cases a <;> cases b <;> simp [x, y, Vert, North, South]
    · cases b <;> simp [u, v, Horiz]
  · rintro ⟨⟨x, i, j, k⟩, ⟨y, l, m, r⟩, ⟨u, u', u''⟩, ⟨v, v', v''⟩, hv, hh, rfl, hp⟩
    let g : Palette := fun d => [false, x, i, if a && b then y else j, if a && b then m else k,
      u'', if b then u' else u, v''].getD d false
    refine ⟨g, by simp, ?_, hp.trans (block_lit ..).symm⟩
    cases a <;> cases b <;>
      simp only [Vert, Horiz, North, South, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ite_true, ite_false, Prod.mk.injEq, and_assoc] at hv hh <;>
      rcases hv with ⟨_, _, _, _⟩ <;> rcases hh with ⟨_, _, _⟩ <;> subst_vars <;> rfl

private def bundle (xs : List Four) := xs.flatMap row4

private theorem bundle_inj : Function.Injective bundle := by
  intro x y
  induction x generalizing y with
  | nil => cases y <;> simp [bundle, row4, wide]
  | cons a l ih =>
    cases y with
    | nil => simp [bundle, row4, wide]
    | cons b r =>
      change row4 a ++ bundle l = row4 b ++ bundle r → _
      intro he
      obtain ⟨h1, h2⟩ := List.append_inj he (by rfl)
      rw [inj4 h1, ih h2]

private def litList (xs : List Four) := ∃ x ∈ xs, x ≠ black4

private theorem lit_cons (x : Four) (l : List Four) :
    litList (x :: l) ↔ x ≠ black4 ∨ litList l := by simp [litList]

private theorem lit_nil : ¬ litList [] := by simp [litList]

private def edgeL (d x : Bool) : Strip := [false, if d then false else x]
private def edgeR (d x z : Bool) : Strip := [if d then x else false, false, z]

private def sideL (d : Bool) (u : Three) : Rim :=
  ⟨edgeL d u.2.2, edgeL (!d) u.2.2, off 14, row3 u⟩

private def sideR (d : Bool) (v : Three) (z : Bool) : Rim :=
  ⟨edgeR d v.2.2 z, edgeR (!d) v.2.2 z, row3 v, off 14⟩

private def West (d : Bool) := if d then invert ∘ westUp else westUp
private def East (d : Bool) := if d then eastUp else invert ∘ eastUp

private theorem left_colors (d : Bool) (r : Rim) (p : Prop) :
    ShowRim 14 2 false (West d) r p ↔
      ∃ u, End3 u ∧ r = sideL d u ∧ (p ↔ u ≠ black3) := by
  have he (u : Three) : sideL d u ≠ blank 14 2 ↔ u ≠ black3 := by
    have hb : sideL d black3 = blank 14 2 := by cases d <;> rfl
    rw [← hb, ne_eq, ne_eq, not_iff_not]
    exact ⟨fun h => inj3 (congrArg Rim.right h), congrArg _⟩
  constructor
  · rintro ⟨g, -, rfl, hp⟩
    have hm : West d g = sideL d (g 2, g 2, g 1) := by cases d <;> rfl
    exact ⟨(g 2, g 2, g 1), rfl, hm, hp.trans (by rw [hm, he])⟩
  · rintro ⟨⟨a, b, c⟩, hu, rfl, hp⟩
    change a = b at hu
    subst b
    exact ⟨fun i => [false, c, a].getD i false, by simp, by cases d <;> rfl,
      hp.trans (he _).symm⟩

private theorem right_colors (d : Bool) (r : Rim) (p : Prop) :
    ShowRim 14 3 false (East d) r p ↔
      ∃ v z, End3 v ∧ r = sideR d v z ∧ (p ↔ v ≠ black3 ∨ z = true) := by
  have he (v : Three) (z : Bool) : sideR d v z ≠ blank 14 3 ↔ v ≠ black3 ∨ z = true := by
    have hb : sideR d black3 false = blank 14 3 := by cases d <;> rfl
    have hj : sideR d v z = sideR d black3 false ↔ v = black3 ∧ z = false := by
      constructor
      · intro h
        exact ⟨inj3 (congrArg Rim.left h), congrArg (fun q => q.top.getD 2 false) h⟩
      · rintro ⟨rfl, rfl⟩; rfl
    rw [← hb, ne_eq, hj]; cases z <;> simp
  constructor
  · rintro ⟨g, -, rfl, hp⟩
    have hm : East d g = sideR d (g 2, g 2, g 1) (g 3) := by cases d <;> rfl
    exact ⟨(g 2, g 2, g 1), g 3, rfl, hm, hp.trans (by rw [hm, he])⟩
  · rintro ⟨⟨a, b, c⟩, z, hu, rfl, hp⟩
    change a = b at hu
    subst b
    exact ⟨fun i => [false, c, a, z].getD i false, by simp, by cases d <;> rfl,
      hp.trans (he _ _).symm⟩

private inductive Links : List Bool → List Four → List Four → Prop
  | nil : Links [] [] []
  | cons {b l x y X Y} : Vert b x y → Links l X Y → Links (b :: l) (x :: X) (y :: Y)

private theorem Links.lengths {l X Y} (h : Links l X Y) :
    X.length = l.length ∧ Y.length = l.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

private def hits (a b : List Bool) := List.zipWith Bool.and a b

private def tailRim (d : Bool) (u v : Three) (z : Bool) (X Y : List Four) : Rim :=
  ⟨bundle X ++ edgeR d v.2.2 z, bundle Y ++ edgeR (!d) v.2.2 z, row3 u, off 14⟩

private def TailView (d : Bool) (a b : List Bool) : View := fun r p =>
  ∃ u v z X Y t, H b u v t ∧ End3 v ∧ Links (hits a b) X Y ∧
    r = tailRim d u v z X Y ∧ (p ↔ t ∨ litList X ∨ litList Y ∨ z = true)

private theorem tail_nil_view (d : Bool) : ShowRim 14 3 false (East d) = TailView d [] [] := by
  funext r p
  apply propext
  rw [right_colors]
  constructor
  · rintro ⟨v, z, hv, rfl, hp⟩
    exact ⟨v, v, z, [], [], v ≠ black3, ⟨rfl, Iff.rfl⟩, hv, .nil, rfl,
      by simpa only [lit_nil, false_or] using hp⟩
  · rintro ⟨u, v, z, X, Y, t, hh, hv, ht, rfl, hp⟩
    cases ht
    change u = v ∧ (t ↔ u ≠ black3) at hh
    obtain ⟨rfl, he⟩ := hh
    exact ⟨u, z, hv, rfl, by simpa only [lit_nil, false_or, he] using hp⟩

private theorem mark_join {A B C D E F G H : Prop} (h : D → E) :
    ((A ∨ B ∨ C ∨ D) ∨ E ∨ F ∨ G ∨ H) ↔ (C ∨ E) ∨ (A ∨ F) ∨ (B ∨ G) ∨ H := by
  grind

private theorem tail_cons_view (d a b : Bool) (as bs : List Bool) :
    View.across (TileView a b) (TailView d as bs) = TailView d (a :: as) (b :: bs) := by
  funext k p
  apply propext
  have hne0 (bs : List Bool) (w v : Three) (j : Prop) (hj : H bs w v j) : w ≠ black3 → j := by
    intro h
    cases bs with
    | nil => exact hj.2.mpr h
    | cons _ _ => obtain ⟨_, _, _, _, h'⟩ := hj; exact h'.mpr (.inl h)
  constructor
  · rintro ⟨l, r, t, q, hl, ⟨w, v, z, X, Y, j, hj, he, hs, rfl, hq⟩, hc, rfl, hp⟩
    obtain ⟨x, y, u, w', hv, hu, rfl, ht⟩ := (tile_colors _ _ _ _).mp hl
    have := inj3 hc
    subst w'
    refine ⟨u, v, z, x::X, y::Y, u ≠ black3 ∨ j, ⟨w, j, hu, hj, Iff.rfl⟩, he, .cons hv hs, ?_, ?_⟩
    · simp only [Across, blockRim, tailRim, bundle, List.flatMap_cons, List.append_assoc]
    · rw [lit_cons, lit_cons, hp, ht, hq]; exact mark_join (hne0 _ _ _ _ hj)
  · rintro ⟨u, v, z, X, Y, t, ⟨w, j, hu, hj, ht⟩, he, hs, rfl, hp⟩
    cases hs with
    | @cons _ _ x y X Y hv hs =>
      refine ⟨_, _, _, _, (tile_colors a b _ _).mpr ⟨x, y, u, w, hv, hu, rfl, Iff.rfl⟩,
        ⟨w, v, z, X, Y, j, hj, he, hs, rfl, Iff.rfl⟩, rfl, ?_, ?_⟩
      · simp only [Across, blockRim, tailRim, bundle, List.flatMap_cons, List.append_assoc]
      · rw [hp, ht, lit_cons, lit_cons]; exact (mark_join (hne0 _ _ _ _ hj)).symm

private def capRow (x : Bool) (u : Three) := End3 u ∧ u.2.2 = x

private def RowRun (bs : List Bool) (l r : Bool) (p : Prop) :=
  ∃ u v, capRow l u ∧ capRow r v ∧ H bs u v p

private def cut (d x z : Bool) (X : List Four) :=
  edgeL d x ++ (bundle X ++ edgeR d x z)

private def bodyRim (d L R z : Bool) (X Y : List Four) : Rim :=
  ⟨cut d (if d then R else L) z X, cut (!d) (if d then L else R) z Y, off 14, off 14⟩

private def Body (d : Bool) (as bs : List Bool) : View := fun k p =>
  ∃ L R z X Y t, RowRun bs L R t ∧ Links (hits as bs) X Y ∧
    k = bodyRim d L R z X Y ∧ (p ↔ t ∨ litList X ∨ litList Y ∨ z = true)

private theorem body_view (d : Bool) (as bs : List Bool) :
    View.across (ShowRim 14 2 false (West d)) (TailView d as bs) = Body d as bs := by
  funext k p
  apply propext
  have hb (u v : Three) (z : Bool) (X Y : List Four) :
      Across (sideL d u) (tailRim d u v z X Y) = bodyRim d u.2.2 v.2.2 z X Y := by
    cases d <;> rfl
  have hm (u v : Three) (t : Prop) (h : H bs u v t) : u ≠ black3 → t := by
    intro hn
    cases bs with
    | nil => exact h.2.mpr hn
    | cons _ _ => obtain ⟨_, _, _, _, he⟩ := h; exact he.mpr (.inl hn)
  constructor
  · rintro ⟨l, r, a, b, hl, ⟨u, v, z, X, Y, t, ht, hv, hs, rfl, hh⟩, he, rfl, hp⟩
    obtain ⟨u', hu, rfl, ha⟩ := (left_colors _ _ _).mp hl
    have := inj3 he
    subst u'
    refine ⟨_, _, z, X, Y, t, ⟨u, v, ⟨hu, rfl⟩, ⟨hv, rfl⟩, ht⟩, hs, hb _ _ _ _ _, ?_⟩
    have := hm _ _ _ ht
    rw [hp, ha, hh]; tauto
  · rintro ⟨L, R, z, X, Y, t, ⟨u, v, ⟨hu, rfl⟩, ⟨hv, rfl⟩, ht⟩, hs, rfl, hp⟩
    refine ⟨_, _, _, _, (left_colors d _ _).mpr ⟨u, hu, rfl, Iff.rfl⟩,
      ⟨u, v, z, X, Y, t, ht, hv, hs, rfl, Iff.rfl⟩, rfl, (hb _ _ _ _ _).symm, ?_⟩
    have := hm _ _ _ ht
    rw [hp]; tauto

private def endLeft (d : Bool) := if d then oddL else evenL
private def endRight (d : Bool) := if d then oddR else evenR

private theorem west_shape (d : Bool) :
    White 14 2 false (endLeft d) = Fixed 14 2 false (West d) := by
  cases d
  · exact evenL_pattern
  · exact oddL_pattern

private theorem east_shape (d : Bool) :
    White 14 3 false (endRight d) = Fixed 14 3 false (East d) := by
  cases d
  · exact evenR_pattern
  · exact oddR_pattern

private def full (n : ℕ) := List.replicate n white4

private def tailMask (d : Bool) (n : ℕ) := tailRim d (true, true, true) (true, true, true) true
  (full n) (full n)

private theorem tile_tail (d : Bool) (as : List Bool) (k : Rim) (D : View) :
    White 14 (12 * as.length + 3) false (trailRows 14 (as.map tile) (endRight d)) k D ↔
      k = tailMask d as.length ∧
        ∃ bs : List Bool, bs.length = as.length ∧ D = TailView d as bs := by
  induction as generalizing k D with
  | nil =>
    simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.zero_add,
      trail_nil (show (endRight d).length = 14 by cases d <;> rfl), east_shape, Fixed,
      tail_nil_view, List.length_eq_zero_iff, exists_eq_left]
    cases d <;> rfl
  | cons a as ih =>
    rw [List.map_cons, List.length_cons, show 12*(as.length + 1)+3 = 12+(12*as.length + 3) by omega,
      matrix_cons _ (by decide) (by decide) (by omega)
        (show ∀ j < 14, ((tile a).getD j []).length = 12 by cases a <;> decide)]
    have merge : Across fullRim (tailMask d as.length) = tailMask d (as.length + 1) := by
      simp only [Across, fullRim, tailMask, tailRim, full, bundle, List.replicate_succ,
        List.flatMap_cons, List.append_assoc]
      rfl
    constructor
    · rintro ⟨l, r, p, q, hl, hr, he, rfl, rfl⟩
      obtain ⟨rfl, bs, hb, rfl⟩ := (ih r q).mp hr
      obtain ⟨rfl, b, rfl⟩ := (variable_patch a _ _ he).mp hl
      exact ⟨merge, b::bs, by simp [hb], tail_cons_view d a b as bs⟩
    · rintro ⟨rfl, bs, hb, rfl⟩
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        refine ⟨fullRim, tailMask d as.length, TileView a b, TailView d as bs, ?_, ?_, rfl,
          merge.symm, (tail_cons_view d a b as bs).symm⟩
        · exact (variable_patch a _ _ rfl).mpr ⟨rfl, b, rfl⟩
        · exact (ih _ _).mpr ⟨rfl, bs, Nat.succ.inj hb, rfl⟩

private def fieldMask (d : Bool) (n : ℕ) := bodyRim d true true true (full n) (full n)
private def tileBand (d : Bool) (as : List Bool) := band (endLeft d) (endRight d) (as.map tile)
private def width (k : ℕ) := 2 + (12*k + 3)

private theorem band_rule (d : Bool) (as : List Bool) (k : Rim) (D : View) :
    White 14 (width as.length) false (tileBand d as) k D ↔
      k = fieldMask d as.length ∧ ∃ bs : List Bool, bs.length = as.length ∧ D = Body d as bs := by
  unfold tileBand width
  rw [matrix_band _ _ (show (endLeft d).length = 14 by cases d <;> rfl) (by decide)
    (by decide) (by omega)
    (show ∀ j < 14, ((endLeft d).getD j []).length = 2 by cases d <;> decide),
    west_shape]
  have merge : Across (West d lights) (tailMask d as.length) = fieldMask d as.length := by
    cases d <;> rfl
  have seam : (West d lights).right = (tailMask d as.length).left := by cases d <;> rfl
  constructor
  · rintro ⟨l, r, p, q, ⟨rfl, rfl⟩, hr, _, rfl, rfl⟩
    obtain ⟨rfl, bs, hb, rfl⟩ := (tile_tail d as _ _).mp hr
    exact ⟨merge, bs, hb, body_view d as bs⟩
  · rintro ⟨rfl, bs, hb, rfl⟩
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, (tile_tail d as _ _).mpr ⟨rfl, bs, hb, rfl⟩, seam, merge.symm,
      (body_view d as bs).symm⟩

private theorem cut_inj {d x y z u : Bool} {X Y : List Four} :
    cut d x z X = cut d y u Y ↔ x = y ∧ z = u ∧ X = Y := by
  have aux {p q : Strip} {l r : Strip} (he : p ++ l = q ++ r) (hs : l.length = r.length) :
      p = q ∧ l = r := by
    have hl := congrArg List.length he
    simp only [List.length_append] at hl
    exact List.append_inj he (by omega)
  constructor
  · intro he
    obtain ⟨hl, hr⟩ := List.append_inj he (by rfl)
    obtain ⟨hxy, he⟩ := aux hr (by rfl)
    have hb := bundle_inj hxy
    cases d <;> simp [edgeL, edgeR] at hl he <;> grind
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem row_uniform {bs : List Bool} (hb : bs ≠ []) (un : ∃ b, ∀ a ∈ bs, a = b)
    {x y : Bool} {p : Prop} (hr : RowRun bs x y p) : x = y ∧ (p ↔ x = true) := by
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨c, hc⟩ := un
  have h := hc b List.mem_cons_self
  subst c
  obtain ⟨u, v, ⟨hu, rfl⟩, ⟨hv, rfl⟩, hh⟩ := hr
  exact horizontal_const b l (fun d hd => hc d (List.mem_cons_of_mem _ hd)) u v p (.inl hu) hv hh

private theorem row_mixed {bs : List Bool} (h : ¬ ∃ b, ∀ a ∈ bs, a = b) :
    RowRun bs false false True := by
  cases bs with
  | nil => exact (h ⟨false, by simp⟩).elim
  | cons b l =>
    have hh : ¬ ∀ a ∈ l, a = b := fun he => h ⟨b, List.forall_mem_cons.mpr ⟨rfl, he⟩⟩
    obtain ⟨u, v, hu, he, hv, hf, hw⟩ := (horizontal_trap b l).mpr hh
    exact ⟨u, v, ⟨hu, he⟩, ⟨hv, hf⟩, hw⟩

private theorem row_dark (bs : List Bool) : RowRun bs false false False := by
  exact ⟨black3, black3, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    dark (R := Horiz) (z := black3) (by intro b; cases b <;> simp [Horiz, black3]) _⟩

private def zeros (n : ℕ) := List.replicate n black4

private theorem no_marks (n : ℕ) : ¬ litList (zeros n) := by simp [litList, zeros]

private theorem zero_links (l : List Bool) : Links l (zeros l.length) (zeros l.length) := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    rw [List.length_cons, zeros, List.replicate_succ]
    exact .cons (by cases t <;> simp [Vert, North, South, black4]) ih

private theorem hits_len {a b : List Bool} (h : b.length = a.length) :
    (hits a b).length = a.length := by
  simp [hits, h]

private theorem passive {a b : List Bool} (h : ∀ x ∈ a, x = false) {X Y}
    (hl : Links (hits a b) X Y) : X = Y := by
  induction a generalizing b X Y with
  | nil => cases hl; rfl
  | cons x a ih =>
    cases b with
    | nil => cases hl; rfl
    | cons z b =>
      cases hl with
      | @cons _ _ u v xs ys hv hh =>
        have huv : u = v := by simpa [Vert, h _ List.mem_cons_self] using hv
        rw [huv, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hh]

private theorem passive_self {a b : List Bool} (h : ∀ x ∈ a, x = false)
    (he : b.length = a.length) {X : List Four} (hx : X.length = a.length) :
    Links (hits a b) X X := by
  induction a generalizing b X with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hx he
    subst b X; exact .nil
  | cons x a ih =>
    cases b with
    | nil => simp at he
    | cons z b =>
      cases X with
      | nil => simp at hx
      | cons u xs =>
        exact .cons (by simp [Vert, h _ List.mem_cons_self])
          (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.succ.inj he) (Nat.succ.inj hx))

/-! ### Top and bottom caps -/

-- The two outer leads are tracks 3 and 1. Track 0 is tied to 2.
private inductive Caps : ℕ → Bool → List Four → Bool → Prop
  | stop (z : Bool) : Caps 0 z [] z
  | more {k x X z} : capped x → Caps k x.2.1 X z → Caps (k + 1) x.2.2.2 (x::X) z

private theorem Caps.size {n l X z} (h : Caps n l X z) : X.length = n := by
  induction h with
  | stop => rfl
  | more _ _ ih => simp [ih]

private theorem Caps.dark (n : ℕ) : Caps n false (zeros n) false := by
  induction n with
  | zero => exact .stop _
  | succ n ih =>
    rw [zeros, List.replicate_succ]
    exact .more (x := black4) rfl ih

private def flipRim (b : Bool) (a : Rim) := if b then invert a else a
private def trim (b : Bool) (F : Pattern) : Pattern := fun g => flipRim b (F g)

private def capRim (b : Bool) (k : ℕ) (x z : Bool) (X : List Four) : Rim :=
  flipRim b ⟨off (12*k + 3), bundle X ++ edgeR false false z, middle x, off 3⟩

private def edgeRim (b : Bool) (x z : Bool) (X : List Four) (k : ℕ) : Rim :=
  flipRim b ⟨off (width k), cut false x z X, off 3, off 3⟩

private def CapTail (b : Bool) (k : ℕ) : View := fun a p =>
  ∃ x z X, Caps k x X z ∧ a = capRim b k x z X ∧
    (p ↔ x = true ∨ z = true ∨ litList X)

private def Ends (b : Bool) (k : ℕ) : View := fun a p =>
  ∃ x z X, Caps k x X z ∧ (b = false → x = false) ∧ a = edgeRim b x z X k ∧
    (p ↔ x = true ∨ z = true ∨ litList X)

private theorem mid_inj {a b : Bool} (h : middle a = middle b) : a = b :=
  (List.cons.inj (List.cons.inj h).2).1

private theorem cap_seed (b : Bool) : ShowRim 3 3 false (trim b northEast) = CapTail b 0 := by
  have he (g : Palette) : trim b northEast g = capRim b 0 (g 1) (g 1) [] := by
    cases b <;> rfl
  have hm (x : Bool) : capRim b 0 x x [] ≠ blank 3 3 ↔ x = true := by
    cases b <;> cases x <;> decide
  funext a p
  apply propext
  constructor
  · rintro ⟨g, -, rfl, hp⟩
    refine ⟨_, _, _, .stop (g 1), he g, ?_⟩
    simpa only [he, hm, lit_nil, or_false, or_self] using hp
  · rintro ⟨x, z, X, hc, rfl, hp⟩
    have heq : X = [] ∧ z = x := by cases hc; exact ⟨rfl, rfl⟩
    obtain ⟨hX, hz⟩ := heq
    subst X z
    refine ⟨fun _ => x, by simp, (he (fun _ => x)).symm, ?_⟩
    simpa only [lit_nil, or_false, or_self, hm] using hp

private def crossbar (b : Bool) (x : Four) : Rim :=
  flipRim b ⟨off 12, row4 x, middle x.2.2.2, middle x.2.1⟩

private theorem bar_colors (b : Bool) (a : Rim) (p : Prop) :
    ShowRim 3 12 false (trim b header) a p ↔
      ∃ x : Four, capped x ∧ a = crossbar b x ∧ (p ↔ x ≠ black4) := by
  have he (x : Four) : crossbar b x ≠ blank 3 12 ↔ x ≠ black4 := by
    have hb : crossbar b black4 = blank 3 12 := by cases b <;> rfl
    rw [← hb, ne_eq, ne_eq, not_iff_not]
    constructor
    · intro h
      cases b
      · exact inj4 (congrArg Rim.bot h)
      · exact inj4 (congrArg Rim.top h)
    · exact congrArg _
  constructor
  · rintro ⟨g, -, rfl, hp⟩
    have hm : trim b header g = crossbar b (g 1, g 2, g 1, g 3) := by cases b <;> rfl
    exact ⟨(g 1, g 2, g 1, g 3), rfl, hm, hp.trans (by rw [hm, he])⟩
  · rintro ⟨⟨i, j, k, l⟩, h, rfl, hp⟩
    change i = k at h
    subst k
    exact ⟨fun n => [false, i, j, l].getD n false, by simp, by cases b <;> rfl,
      hp.trans (he _).symm⟩

private theorem cap_merge (b : Bool) (k : ℕ) (x : Four) (X : List Four) (z : Bool) :
    Across (crossbar b x) (capRim b k x.2.1 z X) = capRim b (k + 1) x.2.2.2 z (x::X) := by
  have h : off (12*(k + 1)+3) = off 12 ++ off (12*k + 3) := by
    rw [show 12*(k + 1)+3 = 12+(12*k + 3) by omega]; exact List.replicate_add _ _ _
  cases b <;> simp only [Across, crossbar, capRim, flipRim, h, invert, bundle, List.flatMap_cons,
    List.append_assoc, ite_true, ite_false, Bool.false_eq_true]

private theorem cap_seam (b : Bool) (k : ℕ) (x : Four) (X : List Four) (y z : Bool) :
    (crossbar b x).right = (capRim b k y z X).left ↔ x.2.1 = y := by
  cases b <;> exact ⟨fun h => mid_inj h, fun h => congrArg middle h⟩

private theorem cap_view (b : Bool) (k : ℕ) :
    View.across (ShowRim 3 12 false (trim b header)) (CapTail b k) = CapTail b (k + 1) := by
  have hm (x : Four) (z : Bool) (X : List Four) :
      ((x ≠ black4) ∨ x.2.1 = true ∨ z = true ∨ litList X) ↔
        (x.2.2.2 = true ∨ z = true ∨ litList (x :: X)) := by
    rw [lit_cons]; unfold black4; grind
  funext r p
  apply propext
  constructor
  · rintro ⟨l, r, t, q, hl, ⟨y, z, X, hc, rfl, hq⟩, he, rfl, hp⟩
    obtain ⟨x, hx, rfl, ht⟩ := (bar_colors _ _ _).mp hl
    have hh := (cap_seam b k x X y z).mp he
    subst y
    exact ⟨_, _, _, .more hx hc, cap_merge b k x X z, by rw [hp, ht, hq, hm]⟩
  · rintro ⟨y, z, X, hc, rfl, hp⟩
    cases hc with
    | @more _ x X z hx h =>
      exact ⟨_, _, _, _, (bar_colors b _ _).mpr ⟨x, hx, rfl, Iff.rfl⟩,
        ⟨_, _, _, h, rfl, Iff.rfl⟩, (cap_seam b k x X _ _).mpr rfl,
        (cap_merge b k x X z).symm, hp.trans (hm _ _ _).symm⟩

private def tipRim (b x : Bool) := flipRim b ⟨off 2, [false, x], off 3, middle x⟩

private theorem tip_colors (b : Bool) (r : Rim) (p : Prop) :
    ShowRim 3 2 (!b) (trim b northWest) r p ↔
      ∃ x : Bool, (b = false → x = false) ∧ r = tipRim b x ∧ (p ↔ x = true) := by
  have he (g : Palette) : trim b northWest g = tipRim b (g 1) := rfl
  have hm (x : Bool) : tipRim b x ≠ blank 3 2 ↔ x = true := by cases b <;> cases x <;> decide
  constructor
  · rintro ⟨g, hg, rfl, hp⟩
    exact ⟨g 1, fun h => hg (by simp [h]), he g, hp.trans (hm _)⟩
  · rintro ⟨x, hx, rfl, hp⟩
    exact ⟨fun _ => x, fun h => hx (by simpa using h), rfl, hp.trans (hm x).symm⟩

private theorem top_merge (b : Bool) (k : ℕ) (x z : Bool) (X : List Four) :
    Across (tipRim b x) (capRim b k x z X) = edgeRim b x z X k := by
  have h : off (width k) = off 2 ++ off (12*k + 3) := List.replicate_add _ _ _
  cases b <;> simp only [Across, tipRim, capRim, edgeRim, flipRim, h, invert,
    ite_true, ite_false, Bool.false_eq_true] <;> rfl

private theorem ends_view (b : Bool) (k : ℕ) :
    View.across (ShowRim 3 2 (!b) (trim b northWest)) (CapTail b k) = Ends b k := by
  funext a p
  apply propext
  have seam (x y z : Bool) (X : List Four) :
      (tipRim b x).right = (capRim b k y z X).left ↔ x = y := by
    cases b <;> exact ⟨fun h => mid_inj h, fun h => congrArg middle h⟩
  constructor
  · rintro ⟨l, r, t, q, hl, ⟨y, z, X, hc, rfl, hq⟩, he, rfl, hp⟩
    obtain ⟨x, hx, rfl, ht⟩ := (tip_colors _ _ _).mp hl
    have hh := (seam x y z X).mp he
    subst y
    exact ⟨x, z, X, hc, hx, top_merge b k x z X, by rw [hp, ht, hq]; tauto⟩
  · rintro ⟨x, z, X, hc, hx, rfl, hp⟩
    exact ⟨_, _, _, _, (tip_colors b _ _).mpr ⟨x, hx, rfl, Iff.rfl⟩,
      ⟨_, _, _, hc, rfl, Iff.rfl⟩, (seam _ _ _ _).mpr rfl,
      (top_merge b k x z X).symm, by rw [hp]; tauto⟩

private def bar (b : Bool) := if b then cup else cap
private def leftTip (b : Bool) := if b then botL else topL
private def rightTip (b : Bool) := if b then botR else topR

private theorem bar_pat (b : Bool) :
    White 3 12 false (bar b) = Fixed 3 12 false (trim b header) := by
  cases b
  · exact cap_pattern
  · exact cup_pattern

private theorem tip_pat (b : Bool) :
    White 3 2 (!b) (leftTip b) = Fixed 3 2 (!b) (trim b northWest) := by
  cases b
  · exact topL_pattern
  · exact botL_pattern

private theorem corner_pat (b : Bool) :
    White 3 3 false (rightTip b) = Fixed 3 3 false (trim b northEast) := by
  cases b
  · exact topR_pattern
  · exact botR_pattern

private def capStrip (b : Bool) (S : Sets) := S.map fun _ => bar b

private theorem cap_tail_rule (b : Bool) (S : Sets) (r : Rim) (D : View) :
    White 3 (12*S.length + 3) false (trailRows 3 (capStrip b S) (rightTip b)) r D ↔
      r = capRim b S.length true true (full S.length) ∧ D = CapTail b S.length := by
  induction S generalizing r D with
  | nil =>
    simp only [capStrip, List.map_nil, List.length_nil, Nat.mul_zero, Nat.zero_add,
      trail_nil (show (rightTip b).length = 3 by cases b <;> rfl), corner_pat, Fixed, cap_seed]
    cases b <;> rfl
  | cons s S ih =>
    have h0 : capStrip b (s::S) = bar b :: capStrip b S := rfl
    rw [h0, List.length_cons, show 12*(S.length + 1)+3 = 12+(12*S.length + 3) by omega,
      matrix_cons _ (by decide) (by decide) (by omega)
        (show ∀ j < 3, ((bar b).getD j []).length = 12 by cases b <;> decide), bar_pat]
    have merge : Across (trim b header lights) (capRim b S.length true true (full S.length)) =
        capRim b (S.length + 1) true true (full (S.length + 1)) := by
      simp only [full, List.replicate_succ]
      exact cap_merge b S.length white4 _ true
    have seam : (trim b header lights).right =
        (capRim b S.length true true (full S.length)).left := by
      cases b <;> rfl
    constructor
    · rintro ⟨l, r, p, q, ⟨rfl, rfl⟩, hr, _, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := (ih _ _).mp hr
      exact ⟨merge, cap_view b S.length⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, _, _, ⟨rfl, rfl⟩, (ih _ _).mpr ⟨rfl, rfl⟩, seam, merge.symm, (cap_view _ _).symm⟩

private def borderBand (b : Bool) (S : Sets) := band (leftTip b) (rightTip b) (capStrip b S)

private theorem border_rule (b : Bool) (S : Sets) (k : Rim) (D : View) :
    White 3 (width S.length) (!b) (borderBand b S) k D ↔
      k = edgeRim b true true (full S.length) S.length ∧ D = Ends b S.length := by
  unfold borderBand width
  rw [matrix_band _ _ (show (leftTip b).length = 3 by cases b <;> rfl) (by decide)
    (by decide) (by omega)
    (show ∀ j < 3, ((leftTip b).getD j []).length = 2 by cases b <;> decide), tip_pat]
  have merge : Across (trim b northWest lights) (capRim b S.length true true (full S.length)) =
      edgeRim b true true (full S.length) S.length := top_merge b S.length true true _
  have seam : (trim b northWest lights).right =
      (capRim b S.length true true (full S.length)).left := by
    cases b <;> rfl
  constructor
  · rintro ⟨l, r, p, q, ⟨rfl, rfl⟩, hr, _, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := (cap_tail_rule b S _ _).mp hr
    exact ⟨merge, ends_view _ _⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, (cap_tail_rule b S _ _).mpr ⟨rfl, rfl⟩, seam, merge.symm,
      (ends_view _ _).symm⟩

/-! ### Stacking the bands

The first band of each pair reads a label. The second returns the horizontal strand to the left
and passes every vertical strand straight through. A choice records the phases in both bands.
-/

private abbrev Choice := ℕ × List Bool × List Bool
private abbrev Plan := List Choice

private def columns (S : Sets) (x : ℕ) := S.map fun s => decide (x ∈ s)
private def emptyRow (k : ℕ) := List.replicate k false

private def Sized (k : ℕ) (p : Plan) : Prop :=
  ∀ a ∈ p, a.2.1.length = k ∧ a.2.2.length = k

private def PairView (S : Sets) (a : Choice) :=
  View.below (Body false (columns S a.1) a.2.1) (Body true (emptyRow S.length) a.2.2)

private def Deck (S : Sets) : Plan → View
  | [] => Ends true S.length
  | a :: p => View.below (PairView S a) (Deck S p)

private def whole (S : Sets) (p : Plan) := View.below (Ends false S.length) (Deck S p)

private def pairMask (k : ℕ) := Below (fieldMask false k) (fieldMask true k)

private theorem band_rule_at (d : Bool) (as : List Bool) (n : ℕ) (h : as.length = n)
    (k : Rim) (D : View) : White 14 (width n) false (tileBand d as) k D ↔
      k = fieldMask d n ∧ ∃ bs : List Bool, bs.length = n ∧ D = Body d as bs := by
  subst n; exact band_rule d as k D

private theorem pair_rows (S : Sets) (x : ℕ) :
    pairRows S x = tileBand false (columns S x) ++ tileBand true (emptyRow S.length) := by
  simp only [pairRows, tileBand, endLeft, endRight, columns, emptyRow, Bool.false_eq_true,
    ite_true, ite_false, List.map_map, Function.comp_def, List.map_const', List.map_replicate]

private theorem band_height (d : Bool) (as : List Bool) : (tileBand d as).length = 14 := by
  simp only [tileBand, band, List.length_map, List.length_range]
  cases d <;> rfl

private theorem pair_height (S : Sets) (x : ℕ) : (pairRows S x).length = 28 := by
  rw [pair_rows, List.length_append, band_height, band_height]

private theorem pair_rule (S : Sets) (x : ℕ) (k : Rim) (D : View) :
    White 28 (width S.length) false (pairRows S x) k D ↔
      k = pairMask S.length ∧ ∃ b c : List Bool, b.length = S.length ∧ c.length = S.length ∧
        D = PairView S (x, b, c) := by
  rw [pair_rows, show 28 = 14 + 14 by rfl, matrix_append _ _ (band_height _ _) (by decide)
    (by decide) (by unfold width; omega)]
  have h1 := band_rule_at false (columns S x) S.length (by simp [columns])
  have h2 := band_rule_at true (emptyRow S.length) S.length (by simp [emptyRow])
  constructor
  · rintro ⟨l, r, t, u, hl, hr, _, rfl, rfl⟩
    obtain ⟨rfl, b, hb, rfl⟩ := (h1 _ _).mp hl
    obtain ⟨rfl, c, hc, rfl⟩ := (h2 _ _).mp hr
    exact ⟨rfl, b, c, hb, hc, rfl⟩
  · rintro ⟨rfl, b, c, hb, hc, rfl⟩
    exact ⟨_, _, _, _, (h1 _ _).mpr ⟨rfl, b, hb, rfl⟩,
      (h2 _ _).mpr ⟨rfl, c, hc, rfl⟩, rfl, rfl, rfl⟩

private def remainder (S : Sets) (xs : List ℕ) := xs.flatMap (pairRows S) ++ borderBand true S
private def depthOf (n : ℕ) := 28 * n + 3

private def deckRim (k n : ℕ) (x z : Bool) (X : List Four) : Rim :=
  ⟨cut false x z X, off (width k), off (depthOf n), off (depthOf n)⟩

private theorem stack_rim (k n : ℕ) (l r s z : Bool) (X Y : List Four) :
    Below (Below (bodyRim false l s z X Y) (bodyRim true r s z Y Y)) (deckRim k n r z Y) =
      deckRim k (n + 1) l z X := by
  have hm : off (depthOf (n + 1)) = off 28 ++ off (depthOf n) := by
    rw [show depthOf (n + 1) = 28 + depthOf n by unfold depthOf; omega]
    exact List.replicate_add _ _ _
  unfold Below bodyRim deckRim
  rw [hm]; rfl

private theorem deck_rule (S : Sets) (xs : List ℕ) (k : Rim) (D : View) :
    White (depthOf xs.length) (width S.length) false (remainder S xs) k D ↔
      k = deckRim S.length xs.length true true (full S.length) ∧
      ∃ p : Plan, p.map Prod.fst = xs ∧ Sized S.length p ∧ D = Deck S p := by
  induction xs generalizing k D with
  | nil =>
    change White 3 (width S.length) (!true) (borderBand true S) k D ↔ _
    rw [border_rule true S]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, [], rfl, by simp [Sized], rfl⟩
    · rintro ⟨rfl, p, hp, _, rfl⟩
      have hh := List.map_eq_nil_iff.mp hp
      subst p; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [show remainder S (x::xs) = pairRows S x ++ remainder S xs by
      simp [remainder, List.append_assoc], List.length_cons,
      show depthOf (xs.length + 1) = 28 + depthOf xs.length by unfold depthOf; omega,
      matrix_append _ _ (pair_height S x) (by decide) (by unfold depthOf; omega)
        (by unfold width; omega)]
    have hm : Below (pairMask S.length) (deckRim S.length xs.length true true (full S.length)) =
        deckRim S.length (xs.length + 1) true true (full S.length) :=
      stack_rim _ _ true true true true (full S.length) (full S.length)
    constructor
    · rintro ⟨l, r, t, u, hl, hr, _, rfl, rfl⟩
      obtain ⟨rfl, b, c, hb, hc, rfl⟩ := (pair_rule _ _ _ _).mp hl
      obtain ⟨rfl, p, hp, hs, rfl⟩ := (ih _ _).mp hr
      exact ⟨hm, (x, b, c)::p, by simp [hp], List.forall_mem_cons.mpr ⟨⟨hb, hc⟩, hs⟩, rfl⟩
    · rintro ⟨rfl, p, hp, hs, rfl⟩
      obtain ⟨⟨x', b, c⟩, p, rfl, he, hp'⟩ := List.map_eq_cons_iff.mp hp
      change x' = x at he
      subst x'
      obtain ⟨⟨hb, hc⟩, ht⟩ := List.forall_mem_cons.mp hs
      exact ⟨_, _, _, _, (pair_rule _ _ _ _).mpr ⟨rfl, b, c, hb, hc, rfl⟩,
        (ih _ _).mpr ⟨rfl, p, hp', ht, rfl⟩, rfl, hm.symm, rfl⟩

private theorem board_size (S : Sets) :
    rows (dense S) = 3 + depthOf S.flatten.length ∧ cols (dense S) = width S.length := by
  constructor
  · have hb : (S.flatten.flatMap (pairRows S)).length = S.flatten.length * 28 := by
      rw [List.length_flatMap]
      simp only [pair_height]
      generalize S.flatten = l
      simp
    simp only [rows, dense, List.length_append, hb, band, List.length_map, List.length_range]
    change 3 + S.flatten.length * 28 + 3 = 3 + (28 * S.flatten.length + 3)
    rw [Nat.mul_comm, Nat.add_assoc]
  · have h := (wfDense S).1
    have hm : (dense S).headD [] ∈ dense S := by
      rw [List.headD_eq_getD, List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
    exact (denseGood S _ hm).1.trans (by unfold width; rw [Nat.mul_comm, Nat.add_assoc])

private theorem off_row (k : ℕ) : row k (fun _ => false) = off k := by
  simp [row, off]

private theorem outer (k n : ℕ) (x y z u : Bool) (X Y : List Four) :
    Below (edgeRim false x y X k) (deckRim k n z u Y) = blank (3 + depthOf n) (width k) := by
  simp only [Below, edgeRim, deckRim, flipRim, Bool.false_eq_true, ite_false, blank, off_row, off,
    List.replicate_add]

private theorem no_trap_iff (S : Sets) :
    PipeLinkFeasible (dense S) ↔ ∃ p : Plan, p.map Prod.fst = S.flatten ∧ Sized S.length p ∧
      ¬ whole S p (blank (3 + depthOf S.flatten.length) (width S.length)) True := by
  rw [patch_iff (wfDense S), (board_size S).1, (board_size S).2]
  have h := matrix_append true (remainder S S.flatten)
    (show (borderBand false S).length = 3 by simp [borderBand, band]; rfl)
    (by decide) (by unfold depthOf; omega : 0 < depthOf S.flatten.length)
    (by unfold width; omega : 0 < width S.length)
  have e : dense S = borderBand false S ++ remainder S S.flatten := by
    simp only [dense, remainder, List.append_assoc]; rfl
  have hp : Patch (3 + depthOf S.flatten.length) (width S.length) true (entry (dense S)) =
      Behavior.below (White 3 (width S.length) true (borderBand false S))
        (White (depthOf S.flatten.length) (width S.length) false (remainder S S.flatten)) := by
    rw [e]; exact h
  rw [hp]
  constructor
  · rintro ⟨_, ⟨l, r, t, q, hl, hr, _, _, rfl⟩, hn⟩
    obtain ⟨rfl, rfl⟩ := (border_rule false S _ _).mp hl
    obtain ⟨rfl, p, hm, hs, rfl⟩ := (deck_rule S S.flatten _ _).mp hr
    exact ⟨p, hm, hs, hn⟩
  · rintro ⟨p, hm, hs, hn⟩
    exact ⟨_, ⟨_, _, _, _, (border_rule false S _ _).mpr ⟨rfl, rfl⟩,
      (deck_rule S S.flatten _ _).mpr ⟨rfl, p, hm, hs, rfl⟩, rfl,
      (outer _ _ _ _ _ _ _ _).symm, rfl⟩, hn⟩

private def breaksAt (S : Sets) (a : Choice) := hits (columns S a.1) a.2.1

-- Every pair conducts the outer strand from left to right and back to the left.
private inductive Snake : Plan → Bool → Bool → Prop → Prop
  | nil (x : Bool) : Snake [] x x False
  | cons {a : Choice} {p l r m y i j t u} :
      RowRun a.2.1 l m i → RowRun a.2.2 r m j → Snake p r y t →
      (u ↔ i ∨ j ∨ t) → Snake (a::p) l y u

private inductive Down (S : Sets) : Plan → List Four → List Four → Prop → Prop
  | nil {X : List Four} {t : Prop} : X.length = S.length → (t ↔ litList X) → Down S [] X X t
  | cons {a p X Y Z t u} : Links (breaksAt S a) X Y → Down S p Y Z t →
      (u ↔ litList X ∨ t) → Down S (a::p) X Z u

private theorem Down.lit {S p X Y t} (h : Down S p X Y t) (hx : litList X) : t := by
  cases h with
  | nil _ ht => exact ht.mpr hx
  | cons _ _ ht => exact ht.mpr (.inl hx)

private theorem Down.sizes {S p X Y t} (h : Down S p X Y t) (hs : Sized S.length p) :
    X.length = S.length ∧ Y.length = S.length := by
  induction h with
  | nil hx _ => exact ⟨hx, hx⟩
  | @cons a p X Y Z t u hl _ _ ih =>
    obtain ⟨⟨ha, _⟩, hp⟩ := List.forall_mem_cons.mp hs
    have ht : a.2.1.length = (columns S a.1).length := by simp [columns, ha]
    exact ⟨hl.lengths.1.trans ((hits_len ht).trans (by simp [columns])), (ih hp).2⟩

private def DeckColors (S : Sets) (p : Plan) : View := fun r t =>
  ∃ l b z X Y i j, Snake p l b i ∧ Down S p X Y j ∧ Caps S.length b Y z ∧
    r = deckRim S.length p.length l z X ∧ (t ↔ i ∨ j ∨ z = true ∨ b = true)

private theorem empty_deck (S : Sets) : Ends true S.length = DeckColors S [] := by
  funext r t
  apply propext
  constructor
  · rintro ⟨x, z, X, h, _, rfl, hp⟩
    exact ⟨x, x, z, X, X, False, litList X, .nil x, .nil h.size Iff.rfl, h, rfl, by rw [hp]; tauto⟩
  · rintro ⟨x, b, z, X, Y, i, j, hs, hd, hc, rfl, hp⟩
    cases hs
    cases hd with
    | nil _ hj =>
      exact ⟨_, _, _, hc, by simp, rfl, by rw [hp, hj]; tauto⟩

private theorem step_marks {i j t q a b z e : Prop} (h : b → q) :
    (((i ∨ a ∨ b ∨ z) ∨ j ∨ b ∨ b ∨ z) ∨ t ∨ q ∨ z ∨ e) ↔
      ((i ∨ j ∨ t) ∨ (a ∨ q) ∨ z ∨ e) := by grind

private theorem deck_colors (S : Sets) (p : Plan) (hs : Sized S.length p) :
    Deck S p = DeckColors S p := by
  induction p with
  | nil => exact empty_deck S
  | cons a p ih =>
    obtain ⟨⟨ha, hb⟩, hs⟩ := List.forall_mem_cons.mp hs
    rw [Deck, ih hs]
    have hpass : ∀ d ∈ emptyRow S.length, d = false := fun _ h => (List.mem_replicate.mp h).2
    have hlen : (emptyRow S.length).length = S.length := List.length_replicate
    funext k t
    apply propext
    constructor
    · rintro ⟨_, _, q, w, ⟨_, _, r, s, ⟨L, M, z, X, Y, u, hr, hx, rfl, h1⟩,
        ⟨R, M', z', Y', Z, v, hs', hy, rfl, h2⟩, he, rfl, h3⟩,
        ⟨R', B, z'', Z', W, i, j, hi, hj, hc, rfl, h4⟩, hf, rfl, h5⟩
      obtain ⟨hM, hz, hY⟩ := (cut_inj (d := true) (x := M) (y := M') (z := z) (u := z')
        (X := Y) (Y := Y')).mp he
      subst M' z' Y'
      have hYZ := passive hpass hy
      subst Z
      obtain ⟨hR, hz, hZ⟩ := (cut_inj (d := false) (x := R) (y := R') (z := z) (u := z'')
        (X := Y) (Y := Z')).mp hf
      subst R' z'' Z'
      refine ⟨L, B, z, X, W, u ∨ v ∨ i, litList X ∨ j, .cons hr hs' hi Iff.rfl,
        .cons hx hj Iff.rfl, hc, stack_rim _ _ L R M z X Y, ?_⟩
      rw [h5, h3, h1, h2, h4]
      exact step_marks hj.lit
    · rintro ⟨L, B, z, X, W, q, w, hq, hw, hc, rfl, ht⟩
      cases hq with
      | @cons _ _ _ R M _ u v i _ hr hs' hi h3 =>
        cases hw with
        | @cons _ _ _ Y _ j _ hx hj h4 =>
          have hy : Links (hits (emptyRow S.length) a.2.2) Y Y :=
            passive_self hpass (hb.trans hlen.symm) ((hj.sizes hs).1.trans hlen.symm)
          refine ⟨_, _, _, _, ⟨_, _, _, _, ⟨L, M, z, X, Y, u, hr, hx, rfl, Iff.rfl⟩,
            ⟨R, M, z, Y, Y, v, hs', hy, rfl, Iff.rfl⟩, rfl, rfl, Iff.rfl⟩,
            ⟨R, B, z, Y, W, i, j, hi, hj, hc, rfl, Iff.rfl⟩, rfl,
            (stack_rim _ _ L R M z X Y).symm, ?_⟩
          rw [ht, h3, h4]
          exact (step_marks hj.lit).symm

private def Trap (S : Sets) (p : Plan) :=
  ∃ b z X Y i j, Caps S.length false X z ∧ Snake p false b i ∧ Down S p X Y j ∧
    Caps S.length b Y z ∧ (i ∨ j ∨ z = true ∨ b = true)

private theorem trap_iff (S : Sets) (p : Plan) (hs : Sized S.length p) :
    whole S p (blank (3 + depthOf p.length) (width S.length)) True ↔ Trap S p := by
  rw [whole, deck_colors S p hs]
  constructor
  · rintro ⟨_, _, t, u, ⟨x, z, X, hx, hpin, rfl, ht⟩,
      ⟨l, b, z', X', Y, i, j, hi, hj, hc, rfl, hu⟩, he, _, hp⟩
    obtain ⟨hl, hz, hX⟩ := (cut_inj (d := false) (x := x) (y := l) (z := z) (u := z')
      (X := X) (Y := X')).mp he
    subst l z' X'
    have h : x = false := hpin rfl
    subst x
    refine ⟨b, z, X, Y, i, j, hx, hi, hj, hc, ?_⟩
    rcases hp.mp trivial with ht'|hu'
    · rcases ht.mp ht' with he|hz|hl
      · contradiction
      · exact .inr (.inr (.inl hz))
      · exact .inr (.inl (hj.lit hl))
    · exact hu.mp hu'
  · rintro ⟨b, z, X, Y, i, j, hx, hi, hj, hc, he⟩
    exact ⟨_, _, _, True, ⟨false, z, X, hx, fun _ => rfl, rfl, Iff.rfl⟩,
      ⟨false, b, z, X, Y, i, j, hi, hj, hc, rfl, iff_of_true trivial he⟩,
      rfl, (outer _ _ _ _ _ _ _ _).symm, by simp⟩

private theorem solution_iff (S : Sets) : PipeLinkFeasible (dense S) ↔
    ∃ p : Plan, p.map Prod.fst = S.flatten ∧ Sized S.length p ∧ ¬ Trap S p := by
  rw [no_trap_iff]
  refine exists_congr fun p => and_congr_right fun hm => and_congr_right fun hs => ?_
  have hl : p.length = S.flatten.length := by simpa using congrArg List.length hm
  rw [← hl, trap_iff S p hs]

private def Uniform (bs : List Bool) := ∃ b, ∀ a ∈ bs, a = b
private def ConstantRows (p : Plan) := ∀ a ∈ p, Uniform a.2.1 ∧ Uniform a.2.2

private theorem snake_dark (p : Plan) : Snake p false false False := by
  induction p with
  | nil => exact .nil _
  | cons a p ih => exact .cons (row_dark _) (row_dark _) ih (by simp)

private theorem snake_bad {p : Plan} (h : ¬ ConstantRows p) : Snake p false false True := by
  induction p with
  | nil => exact (h (by simp [ConstantRows])).elim
  | cons a p ih =>
    by_cases h1 : Uniform a.2.1
    · by_cases h2 : Uniform a.2.2
      · have ht : ¬ ConstantRows p := fun hc => h (List.forall_mem_cons.mpr ⟨⟨h1, h2⟩, hc⟩)
        exact .cons (row_dark _) (row_dark _) (ih ht) (by simp)
      · exact .cons (row_dark _) (row_mixed h2) (snake_dark _) (by simp)
    · exact .cons (row_mixed h1) (row_dark _) (snake_dark _) (by simp)

private theorem snake_good {k : ℕ} (hk : 0 < k) {p : Plan} (hs : Sized k p)
    (hu : ConstantRows p) {x y i} (hh : Snake p x y i) (hx : x = false) : y = false ∧ ¬ i := by
  induction hh with
  | nil => exact ⟨hx, id⟩
  | @cons a p l r m y j t v u h1 h2 _ he ih =>
    obtain ⟨⟨ha, hb⟩, hp⟩ := List.forall_mem_cons.mp hs
    obtain ⟨⟨hA, hB⟩, hU⟩ := List.forall_mem_cons.mp hu
    obtain ⟨hm, hj⟩ := row_uniform (List.ne_nil_of_length_pos (by omega)) hA h1
    obtain ⟨hr, ht⟩ := row_uniform (List.ne_nil_of_length_pos (by omega)) hB h2
    have hr' : r = false := hr.trans (hm.symm.trans hx)
    obtain ⟨hy, hv⟩ := ih hp hU hr'
    exact ⟨hy, by simp [he, hj, ht, hx, hr', hv]⟩

private theorem down_dark {p : Plan} {S : Sets} (hs : Sized S.length p) :
    Down S p (zeros S.length) (zeros S.length) False := by
  induction p with
  | nil => exact .nil List.length_replicate (iff_of_false id (no_marks _))
  | cons a p ih =>
    obtain ⟨⟨ha, _⟩, hp⟩ := List.forall_mem_cons.mp hs
    have hl : (breaksAt S a).length = S.length := by simp [breaksAt, hits, columns, ha]
    have h := zero_links (breaksAt S a)
    rw [hl] at h
    exact .cons h (ih hp) (by simp [no_marks])

private theorem uniform_of_no_trap {S : Sets} {p : Plan} (hs : Sized S.length p)
    (hn : ¬ Trap S p) : ConstantRows p := by
  by_contra h
  exact hn ⟨false, false, _, _, True, False, Caps.dark _, snake_bad h, down_dark hs,
    Caps.dark _, .inl trivial⟩

/-! ### Reading a uniform choice by columns -/

private def yes (a : Choice) := a.2.1.headD false
private def fire (s : List ℕ) (a : Choice) := decide (a.1 ∈ s) && yes a
private def chosen (p : Plan) := (p.filter yes).map Prod.fst

private theorem uniform_breaks {a : Choice} (ha : Uniform a.2.1) (S : Sets)
    (hs : a.2.1.length = S.length) : breaksAt S a = S.map fun s => fire s a := by
  have hq : a.2.1 = List.replicate S.length (yes a) := by
    rw [← hs]
    apply List.eq_replicate_of_mem
    intro x hx
    obtain ⟨b, hb⟩ := ha
    obtain ⟨y, l, he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hx)
    have hy := hb y (by rw [he]; simp)
    rw [yes, he]; exact (hb x hx).trans hy.symm
  unfold breaksAt hits columns
  rw [hq]
  clear hs hq
  induction S with
  | nil => rfl
  | cons s S ih =>
    rw [List.map_cons, List.map_cons, List.length_cons, List.replicate_succ,
      List.zipWith_cons_cons, ih]
    rfl

private inductive ByCol (p : Plan) : Sets → List Four → List Four → Prop → Prop
  | nil {t : Prop} : ¬ t → ByCol p [] [] [] t
  | cons {s S x X y Y i j t} : V (p.map (fire s)) x y i → ByCol p S X Y j →
      (t ↔ i ∨ j) → ByCol p (s::S) (x::X) (y::Y) t

private theorem col_start (S : Sets) (X Y : List Four) (t : Prop) :
    ByCol [] S X Y t ↔ X.length = S.length ∧ Y = X ∧ (t ↔ litList X) := by
  induction S generalizing X Y t with
  | nil =>
    constructor
    · intro h; cases h with
      | nil ht => exact ⟨rfl, rfl, iff_of_false ht lit_nil⟩
    · rintro ⟨hl, rfl, ht⟩
      have he := List.length_eq_zero_iff.mp hl
      subst Y
      exact .nil fun h => lit_nil (ht.mp h)
  | cons s S ih =>
    constructor
    · intro h
      cases h with
      | @cons _ _ x X y Y i j _ hv hc ht =>
        change x = y ∧ (i ↔ x ≠ black4) at hv
        obtain ⟨rfl, hi⟩ := hv
        obtain ⟨hl, rfl, hj⟩ := (ih _ _ _).mp hc
        exact ⟨by simp [hl], rfl, by rw [ht, hi, hj, lit_cons]⟩
    · rintro ⟨hl, rfl, ht⟩
      cases Y with
      | nil => simp at hl
      | cons x X =>
        exact .cons (i := x ≠ black4) (j := litList X) ⟨rfl, Iff.rfl⟩
          ((ih _ _ _).mpr ⟨Nat.succ.inj hl, rfl, Iff.rfl⟩) (ht.trans (lit_cons _ _))

private theorem col_extend (a : Choice) (p : Plan) (S : Sets) (X Y : List Four) (t : Prop) :
    ByCol (a::p) S X Y t ↔ ∃ Z u, Links (S.map fun s => fire s a) X Z ∧ ByCol p S Z Y u ∧
      (t ↔ litList X ∨ u) := by
  induction S generalizing X Y t with
  | nil =>
    constructor
    · intro h; cases h with
      | nil ht => exact ⟨[], False, .nil, .nil id, iff_of_false ht (by simp [lit_nil])⟩
    · rintro ⟨Z, u, hz, hu, ht⟩
      cases hz
      cases hu with
      | nil hn => exact .nil fun h => (ht.mp h).elim lit_nil hn
  | cons s S ih =>
    constructor
    · intro h
      cases h with
      | @cons _ _ x X y Y i j _ hv hc ht =>
        obtain ⟨z, q, hl, hr, hi⟩ := hv
        obtain ⟨Z, u, hz, hu, hj⟩ := (ih _ _ _).mp hc
        refine ⟨z::Z, q ∨ u, .cons hl hz, .cons hr hu Iff.rfl, ?_⟩
        rw [ht, hi, hj, lit_cons]; grind
    · rintro ⟨Z, u, hz, hu, ht⟩
      cases hz with
      | @cons _ _ x z X Z hl hr =>
        cases hu with
        | @cons _ _ _ _ y Y i j _ hv hc he =>
          refine .cons (i := x ≠ black4 ∨ i) (j := litList X ∨ j)
            ⟨z, i, hl, hv, Iff.rfl⟩ ((ih _ _ _).mpr ⟨Z, j, hr, hc, Iff.rfl⟩) ?_
          rw [ht, he, lit_cons]; grind

private theorem down_iff {S : Sets} {p : Plan} (hs : Sized S.length p) (hu : ConstantRows p)
    (X Y : List Four) (t : Prop) : Down S p X Y t ↔ ByCol p S X Y t := by
  induction p generalizing X Y t with
  | nil =>
    rw [col_start]
    constructor
    · intro h; cases h with
      | nil hl ht => exact ⟨hl, rfl, ht⟩
    · rintro ⟨hl, rfl, ht⟩; exact .nil hl ht
  | cons a p ih =>
    obtain ⟨⟨ha, _⟩, hp⟩ := List.forall_mem_cons.mp hs
    obtain ⟨⟨hb, _⟩, hq⟩ := List.forall_mem_cons.mp hu
    rw [col_extend, ← uniform_breaks hb S ha]
    constructor
    · intro h; cases h with
      | cons hl hd ht => exact ⟨_, _, hl, (ih hp hq _ _ _).mp hd, ht⟩
    · rintro ⟨Z, u, hl, hd, ht⟩; exact .cons hl ((ih hp hq _ _ _).mpr hd) ht

private def HitOnce (S : Sets) (p : Plan) := ∀ s ∈ S, (p.map (fire s)).count true = 1

private theorem col_dark (S : Sets) (p : Plan) :
    ByCol p S (zeros S.length) (zeros S.length) False := by
  induction S with
  | nil => exact .nil id
  | cons s S ih =>
    rw [List.length_cons, zeros, List.replicate_succ]
    have hd : V (p.map (fire s)) black4 black4 False :=
      dark (R := Vert) (by intro b; cases b <;> simp [Vert, North, South, black4]) _
    exact .cons hd ih (by simp)

private theorem col_bad {S : Sets} {p : Plan} (h : ¬HitOnce S p) :
    ∃ X Y, Caps S.length false X false ∧ Caps S.length false Y false ∧ ByCol p S X Y True := by
  induction S with
  | nil => exact (h (by simp [HitOnce])).elim
  | cons s S ih =>
    by_cases ha : (p.map (fire s)).count true = 1
    · have ht : ¬ HitOnce S p := fun hp => h (List.forall_mem_cons.mpr ⟨ha, hp⟩)
      obtain ⟨X, Y, hx, hy, hh⟩ := ih ht
      have hd : V (p.map (fire s)) black4 black4 False :=
        dark (R := Vert) (by intro b; cases b <;> simp [Vert, North, South, black4]) _
      exact ⟨_, _, .more (x := black4) rfl hx, .more (x := black4) rfl hy, .cons hd hh (by simp)⟩
    · obtain ⟨x, y, ⟨hx, h1, h2⟩, ⟨hy, h3, h4⟩, hv⟩ := (vertical_trap _).mpr ha
      have hn (v : Four) (hc : capped v) (hb : v.2.1 = false) (he : v.2.2.2 = false) :
          Caps (S.length + 1) false (v::zeros S.length) false := by
        have hd := Caps.dark S.length
        have hh : Caps (S.length + 1) v.2.2.2 (v::zeros S.length) false :=
          Caps.more hc (by rwa [hb])
        rw [he] at hh
        exact hh
      exact ⟨_, _, hn x hx h1 h2, hn y hy h3 h4, .cons hv (col_dark S p) (by simp)⟩

private theorem col_good {S : Sets} {p : Plan} (h : HitOnce S p) {X Y : List Four}
    {z : Bool} {t : Prop} (hx : Caps S.length false X z) (hy : Caps S.length false Y z)
    (hb : ByCol p S X Y t) : z = false ∧ ¬ t := by
  induction S generalizing X Y t with
  | nil =>
    cases hb with
    | nil ht => cases hx; exact ⟨rfl, ht⟩
  | cons s S ih =>
    obtain ⟨ha, hS⟩ := List.forall_mem_cons.mp h
    cases hb with
    | @cons _ _ x X y Y i j _ hv hc ht =>
      obtain ⟨hn, hs, hi⟩ := (vone _ ha _ _ _).mp hv
      have step {v : Four} {vs : List Four} (hv : Caps (S.length + 1) false (v::vs) z)
          (h : North v ∨ South v) : v = black4 ∧ Caps S.length false vs z := by
        have he : v.2.2.2 = false ∧ capped v ∧ Caps S.length v.2.1 vs z := by
          generalize hz : false = q at hv
          cases hv with
          | more hg ht => exact ⟨rfl, hg, ht⟩
        have h0 : v = black4 := by
          simp only [North, South, capped, black4] at *; grind
        subst v; exact ⟨rfl, he.2.2⟩
      obtain ⟨rfl, hx'⟩ := step hx (.inl hn)
      obtain ⟨rfl, hy'⟩ := step hy (.inr hs)
      obtain ⟨hz, hj⟩ := ih hS hx' hy' hc
      exact ⟨hz, by simp [ht, hi, hj]⟩

private theorem no_trap {S : Sets} {p : Plan} (hp : p.map Prod.fst = S.flatten)
    (hs : Sized S.length p) : ¬Trap S p ↔ ConstantRows p ∧ HitOnce S p := by
  constructor
  · intro ht
    have hu := uniform_of_no_trap hs ht
    refine ⟨hu, ?_⟩
    by_contra hn
    obtain ⟨X, Y, hx, hy, hb⟩ := col_bad hn
    exact ht ⟨false, false, X, Y, False, True, hx, snake_dark _,
      (down_iff hs hu _ _ _).mpr hb, hy, .inr (.inl trivial)⟩
  · rintro ⟨hu, hc⟩ ⟨b, z, X, Y, i, j, hx, hi, hj, hy, he⟩
    have h1 : b = false ∧ ¬i := by
      cases S with
      | nil =>
        have e : p = [] := List.map_eq_nil_iff.mp hp
        subst p; cases hi; exact ⟨rfl, id⟩
      | cons s S => exact snake_good (by simp) hs hu hi rfl
    obtain ⟨rfl, hni⟩ := h1
    have h2 := col_good hc hx hy ((down_iff hs hu _ _ _).mp hj)
    simp [hni, h2.1, h2.2] at he

private theorem fire_count (s : List ℕ) (p : Plan) :
    (p.map (fire s)).count true = ((chosen p).filter (· ∈ s)).length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.map_cons, List.count_cons, ih]
    by_cases h : a.1 ∈ s <;> cases e' : yes a <;> simp [fire, chosen, e', h]

private theorem choose_sublist (p : Plan) : (chosen p).Sublist (p.map Prod.fst) :=
  List.filter_sublist.map _

private theorem choose_plan {X W : List ℕ} (h : W.Sublist X) (k : ℕ) (hk : 0 < k) :
    ∃ p : Plan, p.map Prod.fst = X ∧ Sized k p ∧ ConstantRows p ∧ chosen p = W := by
  have step (b : Bool) : (List.replicate k b).headD false = b := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hn, List.replicate_succ]; rfl
  have hu (b : Bool) : Uniform (List.replicate k b) :=
    ⟨b, fun _ he => (List.mem_replicate.mp he).2⟩
  induction h with
  | slnil => exact ⟨[], rfl, by simp [Sized], by simp [ConstantRows], rfl⟩
  | cons a h ih =>
    obtain ⟨p, hp, hs, hc, rfl⟩ := ih
    refine ⟨(a, List.replicate k false, List.replicate k false)::p, by simp [hp],
      List.forall_mem_cons.mpr ⟨⟨List.length_replicate, List.length_replicate⟩, hs⟩,
      List.forall_mem_cons.mpr ⟨⟨hu _, hu _⟩, hc⟩, ?_⟩
    simp only [chosen, List.filter_cons, yes, step, Bool.false_eq_true, ite_false]
  | cons_cons a h ih =>
    obtain ⟨p, hp, hs, hc, rfl⟩ := ih
    refine ⟨(a, List.replicate k true, List.replicate k false)::p, by simp [hp],
      List.forall_mem_cons.mpr ⟨⟨List.length_replicate, List.length_replicate⟩, hs⟩,
      List.forall_mem_cons.mpr ⟨⟨hu _, hu _⟩, hc⟩, ?_⟩
    simp only [chosen, List.filter_cons, yes, step, ite_true, List.map_cons]

private theorem dense_iff (S : Sets) : Selection S ↔ PipeLinkFeasible (dense S) := by
  rw [solution_iff]
  constructor
  · rintro ⟨W, hw, ht⟩
    by_cases he : S = []
    · subst S
      have hs : Sized 0 [] := by simp [Sized]
      exact ⟨[], rfl, hs, (no_trap (S := []) rfl hs).mpr
        ⟨by simp [ConstantRows], by simp [HitOnce]⟩⟩
    obtain ⟨p, hp, hs, hu, rfl⟩ := choose_plan hw S.length (List.length_pos_of_ne_nil he)
    refine ⟨p, hp, hs, (no_trap hp hs).mpr ⟨hu, fun s h => ?_⟩⟩
    rw [fire_count]; exact ht s h
  · rintro ⟨p, hp, hs, hn⟩
    have hu := ((no_trap hp hs).mp hn).2
    exact ⟨chosen p, hp ▸ choose_sublist p, fun s h => (fire_count s p).symm.trans (hu _ h)⟩

end MetaMathlibExt.Complexity.NPComplete.PipeLink.Side

namespace MetaMathlibExt.Complexity.NPComplete.PipeLink

private theorem exact_reduction : Cslib.Complexity.PolyManyOneRed
    ExactHittingSet.exactHittingSetDec pipeLinkDec :=
  ⟨emit, encoder_iff.mpr fun S _ => Side.dense_iff S⟩

/-- **PIPE LINK is NP-complete.** Source: Uejima, Suzuki and Okada (2017), Theorem 1. -/
public theorem pipeLink_npComplete :
    pipeLinkDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pipeLinkDec := by
  refine ⟨pipeLink_mem_NP, fun L hL => ?_⟩
  exact Cslib.Complexity.PolyManyOneRed.trans (Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL)
    ExactHittingSet.satDec_polyManyOneRed_exactHittingSet) exact_reduction

end MetaMathlibExt.Complexity.NPComplete.PipeLink
