/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SpiralGalaxiesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Board
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SPIRAL GALAXIES belongs to NP

The certificate lists the cells of the board, each with the centre of its galaxy and a level. The
first cell whose square contains the centre is the root of the galaxy, and every other cell must
have a side-adjacent cell of the same galaxy with a smaller level, which certifies that the
galaxies are connected. In the other direction, the distances to the roots inside the galaxies are
levels bounded by the number of cells.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MaximumWeightConnectedSubgraph (length_encode_list_le)

/-- An entry of a certificate: a cell, the centre of its galaxy and its level. -/
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-- The conditions on a certificate `L` for the puzzle `i`. -/
private def Valid (i : SpiralGalaxiesInstance) (L : List Entry) : Prop :=
  WellFormed i ∧
  (∀ r ∈ List.range (rows i), ∀ c ∈ List.range (cols i), ∃ e ∈ L, e.1.1 = r ∧ e.1.2 = c) ∧
  ∀ e ∈ L, (e.1.1 < rows i ∧ e.1.2 < cols i) ∧
    (∃ k ∈ centres i, e.2.1.1 = k.1 ∧ e.2.1.2 = k.2) ∧
    (∃ f ∈ L, f.1.1 + e.1.1 + 1 = e.2.1.1 ∧ f.1.2 + e.1.2 + 1 = e.2.1.2 ∧
      f.2.1.1 = e.2.1.1 ∧ f.2.1.2 = e.2.1.2) ∧
    ((e.1.1 = (e.2.1.1 - 1) / 2 ∧ e.1.2 = (e.2.1.2 - 1) / 2) ∨
      ∃ f ∈ L, ((e.1.1 = f.1.1 ∧ (e.1.2 + 1 = f.1.2 ∨ f.1.2 + 1 = e.1.2)) ∨
        (e.1.2 = f.1.2 ∧ (e.1.1 + 1 = f.1.1 ∨ f.1.1 + 1 = e.1.1))) ∧
          (f.2.1.1 = e.2.1.1 ∧ f.2.1.2 = e.2.1.2) ∧ f.2.2 < e.2.2) ∧
    (∀ f ∈ L, ¬ (f.1.1 = e.1.1 ∧ f.1.2 = e.1.2) ∨
      ((f.2.1.1 = e.2.1.1 ∧ f.2.1.2 = e.2.1.2) ∧ f.2.2 = e.2.2)) ∧
    ∀ k ∈ centres i, ¬ ((2 * e.1.1 < k.1 + 1 ∧ k.1 < 2 * e.1.1 + 3) ∧
      2 * e.1.2 < k.2 + 1 ∧ k.2 < 2 * e.1.2 + 3) ∨ (e.2.1.1 = k.1 ∧ e.2.1.2 = k.2)

private theorem mem_centres {i : SpiralGalaxiesInstance} (hw : WellFormed i) {k : ℕ × ℕ} :
    k ∈ centres i ↔
      k.1 ≤ 2 * rows i ∧ k.2 ≤ 2 * cols i ∧ (i.getD k.1 []).getD k.2 false = true := by
  conv_lhs => rw [eq_board hw]
  exact mem_centres_board

/-- A puzzle with a valid certificate is well formed and has a solution. -/
private theorem sound {i : SpiralGalaxiesInstance} {L : List Entry} (h : Valid i L) :
    WellFormed i ∧ SpiralGalaxiesFeasible i := by
  obtain ⟨hw, hcover, hall⟩ := h
  have hR : 0 < rows i := by have := hw.2.1; unfold rows; omega
  have hC : 0 < cols i := by have := hw.2.2.2.1; unfold cols; omega
  have hex (r c : ℕ) (h : r < rows i ∧ c < cols i) : ∃ e ∈ L, e.1.1 = r ∧ e.1.2 = c :=
    hcover r (List.mem_range.2 h.1) c (List.mem_range.2 h.2)
  choose! E hE using hex
  -- the entries of a certificate are determined by their cells
  have hfun {f : Entry} (hf : f ∈ L) : (E f.1.1 f.1.2).2 = f.2 := by
    obtain ⟨hmem, h₁, h₂⟩ := hE f.1.1 f.1.2 (hall f hf).1
    obtain ⟨⟨h₃, h₄⟩, h₅⟩ := ((hall f hf).2.2.2.2.1 _ hmem).resolve_left fun h => h ⟨h₁, h₂⟩
    exact Prod.ext (Prod.ext h₃ h₄) h₅
  refine ⟨hw, ?_⟩
  have := feasible_of_owner (R := rows i) (C := cols i)
    (mark := fun a b => (i.getD a []).getD b false) hR hC (fun r c => (E r c).2.1)
    (fun r c => (E r c).2.2) (fun r c hr hc => ?_) (fun a b r c ha hb hm hr hc ht => ?_)
    (fun r c hr hc => ?_) (fun r c hr hc => ?_)
  · rwa [← eq_board hw] at this
  · obtain ⟨hmem, -⟩ := hE r c ⟨hr, hc⟩
    obtain ⟨k, hk, h₁, h₂⟩ := (hall _ hmem).2.1
    rw [show (E r c).2.1 = k from Prod.ext h₁ h₂]
    exact (mem_centres hw).1 hk
  · obtain ⟨hmem, h₁, h₂⟩ := hE r c ⟨hr, hc⟩
    unfold Touches at ht
    obtain ⟨h₃, h₄⟩ := ((hall _ hmem).2.2.2.2.2 (a, b)
      ((mem_centres hw).2 ⟨ha, hb, hm⟩)).resolve_left fun h => h ⟨⟨by omega, by omega⟩, by omega,
        by omega⟩
    exact Prod.ext h₃ h₄
  · obtain ⟨hmem, h₁, h₂⟩ := hE r c ⟨hr, hc⟩
    obtain ⟨f, hf, h₃, h₄, h₅, h₆⟩ := (hall _ hmem).2.2.1
    refine ⟨f.1.1, f.1.2, (hall f hf).1.1, (hall f hf).1.2, by omega, by omega, ?_⟩
    rw [hfun hf]
    exact Prod.ext h₅ h₆
  · obtain ⟨hmem, h₁, h₂⟩ := hE r c ⟨hr, hc⟩
    rcases (hall _ hmem).2.2.2.1 with h₃ | ⟨f, hf, h₃, ⟨h₄, h₅⟩, h₆⟩
    · exact .inl (by omega)
    · refine .inr ⟨f.1.1, f.1.2, (hall f hf).1.1, (hall f hf).1.2, by unfold Beside; omega, ?_, ?_⟩
      · rw [hfun hf]
        exact Prod.ext h₄ h₅
      · rw [hfun hf]
        exact h₆

/-- A solved puzzle has a valid certificate with one entry per cell and bounded numbers. -/
private theorem complete {i : SpiralGalaxiesInstance} (hw : WellFormed i)
    (h : SpiralGalaxiesFeasible i) :
    ∃ L, Valid i L ∧ L.length = rows i * cols i ∧ ∀ e ∈ L, (e.1.1 < rows i ∧ e.1.2 < cols i) ∧
      (e.2.1.1 ≤ 2 * rows i ∧ e.2.1.2 ≤ 2 * cols i) ∧ e.2.2 ≤ rows i * cols i := by
  classical
  obtain ⟨g, hg⟩ := h
  have hR : 0 < rows i := by have := hw.2.1; unfold rows; omega
  have hC : 0 < cols i := by have := hw.2.2.2.1; unfold cols; omega
  have hk (j) := (mem_centres hw).1 (List.get_mem (centres i) j)
  -- the root of a galaxy
  let root (j : Fin (centres i).length) : Fin (rows i) × Fin (cols i) :=
    (⟨(((centres i).get j).1 - 1) / 2, by have := (hk j).1; omega⟩,
      ⟨(((centres i).get j).2 - 1) / 2, by have := (hk j).2.1; omega⟩)
  have hroot (j) : g (root j) = j := by
    have h₁ := (hk j).1
    have h₂ := (hk j).2.1
    apply (hg j).1 <;> dsimp only [root] <;> omega
  let G (j) := (SimpleGraph.pathGraph (rows i) □ SimpleGraph.pathGraph (cols i)).induce
    {p | g p = j}
  -- the distance to the root inside the galaxy
  let d (j) (p : Fin (rows i) × Fin (cols i)) : ℕ :=
    if h : g p = j then (G j).dist ⟨root j, hroot j⟩ ⟨p, h⟩ else 0
  let E (p : Fin (rows i) × Fin (cols i)) : Entry :=
    ((p.1, p.2), (centres i).get (g p), d (g p) p)
  let L := (Finset.univ : Finset (Fin (rows i) × Fin (cols i))).toList.map E
  have hmem (p) : E p ∈ L := List.mem_map_of_mem (by simp)
  have hex (e : Entry) (he : e ∈ L) : ∃ p, E p = e := by
    obtain ⟨p, -, hp⟩ := List.mem_map.1 he
    exact ⟨p, hp⟩
  refine ⟨L, ⟨hw, fun r hr c hc => ⟨_, hmem (⟨r, List.mem_range.1 hr⟩, ⟨c, List.mem_range.1 hc⟩),
    rfl, rfl⟩, fun e he => ?_⟩, by simp [L], fun e he => ?_⟩
  · obtain ⟨p, rfl⟩ := hex e he
    refine ⟨⟨p.1.2, p.2.2⟩, ⟨_, List.get_mem _ _, rfl, rfl⟩, ?_, ?_, fun f hf => ?_,
      fun k hk' => ?_⟩
    · obtain ⟨q, hq, h₁, h₂⟩ := (hg (g p)).2.1 p rfl
      exact ⟨E q, hmem q, h₁, h₂, by dsimp only [E]; rw [hq], by dsimp only [E]; rw [hq]⟩
    · by_cases hp : p = root (g p)
      · refine .inl ⟨?_, ?_⟩
        · exact congrArg (fun q : Fin (rows i) × Fin (cols i) => (q.1 : ℕ)) hp
        · exact congrArg (fun q : Fin (rows i) × Fin (cols i) => (q.2 : ℕ)) hp
      · have hne : (⟨p, rfl⟩ : {q | g q = g p}) ≠ ⟨root (g p), hroot (g p)⟩ :=
          fun h => hp (congrArg Subtype.val h)
        obtain ⟨⟨q, hq⟩, hadj, hdist⟩ := SimpleGraph.exists_parent (hg (g p)).2.2 hne
        have hadj' := SimpleGraph.boxProd_adj.1 (SimpleGraph.comap_adj.1 hadj)
        rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.ext_iff]
          at hadj'
        have hq' : g q = g p := hq
        refine .inr ⟨E q, hmem q, ?_, ⟨by dsimp only [E]; rw [hq'], by dsimp only [E]; rw [hq']⟩,
          ?_⟩
        · change (((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1) ∧ (p.2 : ℕ) = q.2) ∨
            (((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2) ∧ (p.1 : ℕ) = q.1) at hadj'
          dsimp only [E]
          omega
        · dsimp only [E]
          rw [hq']
          dsimp only [d]
          rw [dite_eq_left hq', dite_eq_left rfl]
          change _ + 1 = _ at hdist
          exact Nat.lt_of_succ_le hdist.le
    · obtain ⟨q, rfl⟩ := hex f hf
      by_cases hpq : q = p
      · subst hpq; exact .inr ⟨⟨rfl, rfl⟩, rfl⟩
      · exact .inl fun h => hpq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    · obtain ⟨j, rfl⟩ := List.get_of_mem hk'
      by_cases ht : (2 * (p.1 : ℕ) < ((centres i).get j).1 + 1 ∧
          ((centres i).get j).1 < 2 * (p.1 : ℕ) + 3) ∧
          2 * (p.2 : ℕ) < ((centres i).get j).2 + 1 ∧ ((centres i).get j).2 < 2 * (p.2 : ℕ) + 3
      · have : g p = j := (hg j).1 p (by omega) (by omega) (by omega) (by omega)
        subst this
        exact .inr ⟨rfl, rfl⟩
      · exact .inl ht
  · obtain ⟨p, rfl⟩ := hex e he
    refine ⟨⟨p.1.2, p.2.2⟩, ⟨(hk _).1, (hk _).2.1⟩, ?_⟩
    dsimp only [E, d]
    rw [dite_eq_left rfl]
    obtain ⟨w, hw', hl⟩ := ((hg (g p)).2.2.preconnected ⟨root (g p), hroot (g p)⟩
      ⟨p, rfl⟩).exists_path_of_dist
    have hcard := Fintype.card_le_of_injective (fun z : {q | g q = g p} => z.val)
      Subtype.val_injective
    rw [← hl]
    exact hw'.length_lt.le.trans (by simpa using hcard)

/-! ### Polynomial-time predicates -/

section predicates

variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

open Classical in
/-- A predicate whose truth value is raw polynomial-time. -/
private def RawPred (P : α → Prop) : Prop := PolyRaw fun a => decide (P a)

private theorem RawPred.congr {P Q : α → Prop} (h : RawPred P) (hPQ : ∀ a, P a ↔ Q a) :
    RawPred Q :=
  PolyRaw.congr h fun a => decide_eq_decide.2 (hPQ a)

private theorem RawPred.of_bool {f : α → Bool} (h : PolyRaw f) : RawPred fun a => f a = true :=
  PolyRaw.congr h fun a => by simp

private theorem RawPred.to_bool {f : α → Bool} (h : RawPred fun a => f a = true) : PolyRaw f :=
  PolyRaw.congr h fun a => by simp

private theorem RawPred.and {P Q : α → Prop} (hP : RawPred P) (hQ : RawPred Q) :
    RawPred fun a => P a ∧ Q a :=
  (PolyRaw.boolOp (· && ·) hP hQ).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem RawPred.or {P Q : α → Prop} (hP : RawPred P) (hQ : RawPred Q) :
    RawPred fun a => P a ∨ Q a :=
  (PolyRaw.boolOp (· || ·) hP hQ).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem RawPred.not {P : α → Prop} (hP : RawPred P) : RawPred fun a => ¬ P a :=
  (PolyRaw.boolOp (fun b _ => !b) hP hP).congr fun a => by simp

private theorem RawPred.eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    RawPred fun a => f a = g a :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun a => by simp

private theorem RawPred.lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    RawPred fun a => f a < g a :=
  ((hf.pair hg).comp PolyRaw.natLt).congr fun a => by simp

private theorem RawPred.exists {l : α → List β} {P : α → β → Prop} (hl : PolyRaw l)
    (hP : RawPred fun p : α × β => P p.1 p.2) : RawPred fun a => ∃ b ∈ l a, P a b := by
  classical
  have h := RawPred.lt (PolyRaw.const (α := α) 0)
    ((PolyRaw.listFlatMap (f := fun a b => if decide (P a b) then [true] else []) hl
      (PolyRaw.ite hP (PolyRaw.const [true]) (PolyRaw.const []))).comp PolyRaw.length)
  refine h.congr fun a => ?_
  rw [List.length_pos_iff, ne_eq, List.flatMap_eq_nil_iff]
  simp

private theorem RawPred.forall {l : α → List β} {P : α → β → Prop} (hl : PolyRaw l)
    (hP : RawPred fun p : α × β => P p.1 p.2) : RawPred fun a => ∀ b ∈ l a, P a b :=
  (RawPred.exists (P := fun a b => ¬ P a b) hl hP.not).not.congr fun a => by simp

end predicates

/-! ### The verifier -/

private theorem raw_row {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {i : α → SpiralGalaxiesInstance} {a : α → ℕ} (hi : PolyRaw i) (ha : PolyRaw a) :
    PolyRaw fun x => (i x).getD (a x) [] := by
  refine (((hi.pair ha).comp PolyRaw.dropTakeOne).comp PolyRaw.flatten).congr fun x => ?_
  change (((i x).drop (a x)).take 1).flatten = _
  by_cases h : a x < (i x).length
  · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]; simp [List.getD, h]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [List.getD, show (i x).length ≤ a x by omega]

private theorem raw_entry {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {l : α → List Bool} {b : α → ℕ} (hl : PolyRaw l) (hb : PolyRaw b) :
    PolyRaw fun x => (l x).getD (b x) false := by
  refine ((RawPred.exists (P := fun _ e => e = true) ((hl.pair hb).comp PolyRaw.dropTakeOne)
    (RawPred.of_bool PolyRaw.snd)).congr fun x => ?_).to_bool
  change (∃ e ∈ ((l x).drop (b x)).take 1, e = true) ↔ _
  by_cases h : b x < (l x).length
  · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]; simp [List.getD, h]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [List.getD, show (l x).length ≤ b x by omega]

private theorem raw_centres : PolyRaw centres := by
  have hw : PolyRaw fun i : SpiralGalaxiesInstance => List.range (i.getD 0 []).length :=
    (raw_row PolyRaw.id (PolyRaw.const 0)).comp PolyRaw.rangeLength
  refine (PolyRaw.listFlatMap (h := fun i : SpiralGalaxiesInstance => List.range i.length)
    (f := fun i a => (List.range (i.getD 0 []).length).flatMap fun b =>
      if (i.getD a []).getD b false then [(a, b)] else []) PolyRaw.rangeLength
    (PolyRaw.listFlatMap
      (h := fun p : SpiralGalaxiesInstance × ℕ => List.range (p.1.getD 0 []).length)
      (f := fun p b => if (p.1.getD p.2 []).getD b false then [(p.2, b)] else [])
      (PolyRaw.fst.comp hw) (PolyRaw.ite
        (raw_entry (raw_row (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd))
          PolyRaw.snd)
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).singleton PolyRaw.nil))).congr
    fun i => ?_
  unfold centres
  refine List.flatMap_congr fun a _ => ?_
  induction List.range (i.getD 0 []).length with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases (i.getD a []).getD b false <;> simp

private abbrev Input := SpiralGalaxiesInstance × List Entry

private theorem raw_valid : RawPred fun q : Input => Valid q.1 q.2 := by
  have hi : PolyRaw fun q : Input => q.1 := PolyRaw.fst
  have hL : PolyRaw fun q : Input => q.2 := PolyRaw.snd
  have hh : PolyRaw fun q : Input => q.1.length := hi.comp PolyRaw.length
  have hw : PolyRaw fun q : Input => (q.1.getD 0 []).length :=
    (raw_row hi (PolyRaw.const 0)).comp PolyRaw.length
  have hrows : PolyRaw fun q : Input => rows q.1 := hh.natDiv (PolyRaw.const 2)
  have hcols : PolyRaw fun q : Input => cols q.1 := hw.natDiv (PolyRaw.const 2)
  -- well-formedness
  have hwf : RawPred fun q : Input => WellFormed q.1 := by
    have h := (RawPred.eq hh ((hrows.natAdd hrows).natAdd (PolyRaw.const 1))).and
      ((RawPred.lt (PolyRaw.const 2) hh).and
        ((RawPred.eq hw ((hcols.natAdd hcols).natAdd (PolyRaw.const 1))).and
          ((RawPred.lt (PolyRaw.const 2) hw).and
            (RawPred.forall (P := fun (q : Input) row => row.length = (q.1.getD 0 []).length) hi
              (RawPred.eq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.fst.comp hw))))))
    refine h.congr fun q => ?_
    unfold WellFormed rows cols
    refine and_congr (by omega) (and_congr (by omega) (and_congr (by omega)
      (and_congr (by omega) Iff.rfl)))
  -- the ranges of rows and columns
  have hrange (g : Input → ℕ) (hg : PolyRaw g)
      (hb : ∀ q, g q ≤ (bitEncode q.1).length) : PolyRaw fun q => List.range (g q) := by
    refine PolyRaw.range hg Polynomial.X fun q => ?_
    have := hb q
    rw [PolyRaw.encode_prod, List.length_append, Polynomial.eval_X, length_delimit]
    omega
  have hRr := hrange _ hrows fun q => by
    have := PolyRaw.length_le_encode_list q.1
    unfold rows; omega
  have hRc := hrange _ hcols fun q => by
    have h : (q.1.getD 0 []).length ≤ (bitEncode q.1).length := by
      obtain ⟨_ | ⟨row, i⟩, L⟩ := q
      · simp
      · have := PolyRaw.length_le_encode_list row
        simp only [List.getD_cons_zero, PolyRaw.encode_cons, List.length_append, length_delimit]
        omega
    unfold cols; omega
  have hcover : RawPred fun q : Input => ∀ r ∈ List.range (rows q.1), ∀ c ∈ List.range (cols q.1),
      ∃ e ∈ q.2, e.1.1 = r ∧ e.1.2 = c := by
    refine RawPred.forall (P := fun (q : Input) r => ∀ c ∈ List.range (cols q.1),
      ∃ e ∈ q.2, e.1.1 = r ∧ e.1.2 = c) hRr ?_
    refine RawPred.forall (P := fun (p : Input × ℕ) c => ∃ e ∈ p.1.2, e.1.1 = p.2 ∧ e.1.2 = c)
      (PolyRaw.fst.comp hRc) ?_
    refine RawPred.exists (P := fun (p : (Input × ℕ) × ℕ) e => e.1.1 = p.1.2 ∧ e.1.2 = p.2)
      ((PolyRaw.fst.comp PolyRaw.fst).comp hL) ?_
    have he : PolyRaw fun p : ((Input × ℕ) × ℕ) × Entry => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
    exact (RawPred.eq (he.comp PolyRaw.fst) ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd)).and
      (RawPred.eq (he.comp PolyRaw.snd) (PolyRaw.fst.comp PolyRaw.snd))
  -- the coordinates of an entry
  have entry {γ : Type} [MetaMathlibExt.BitstringEncoding γ] {f : γ → Entry} (hf : PolyRaw f) :
      (PolyRaw fun x => (f x).1.1) ∧ (PolyRaw fun x => (f x).1.2) ∧
        (PolyRaw fun x => (f x).2.1.1) ∧ (PolyRaw fun x => (f x).2.1.2) ∧
          PolyRaw fun x => (f x).2.2 :=
    ⟨(hf.comp PolyRaw.fst).comp PolyRaw.fst, (hf.comp PolyRaw.fst).comp PolyRaw.snd,
      ((hf.comp PolyRaw.snd).comp PolyRaw.fst).comp PolyRaw.fst,
      ((hf.comp PolyRaw.snd).comp PolyRaw.fst).comp PolyRaw.snd,
      (hf.comp PolyRaw.snd).comp PolyRaw.snd⟩
  obtain ⟨er, ec, ea, eb, -⟩ := entry (γ := Input × Entry) PolyRaw.snd
  obtain ⟨er', ec', ea', eb', el'⟩ := entry (γ := (Input × Entry) × Entry)
    (PolyRaw.fst.comp PolyRaw.snd)
  obtain ⟨fr, fc, fa, fb, fl⟩ := entry (γ := (Input × Entry) × Entry) PolyRaw.snd
  obtain ⟨er'', ec'', ea'', eb'', -⟩ := entry (γ := (Input × Entry) × (ℕ × ℕ))
    (PolyRaw.fst.comp PolyRaw.snd)
  have hL' : PolyRaw fun p : Input × Entry => p.1.2 := PolyRaw.fst.comp hL
  have hK' : PolyRaw fun p : Input × Entry => centres p.1.1 := (PolyRaw.fst.comp hi).comp
    raw_centres
  have ka : PolyRaw fun p : (Input × Entry) × (ℕ × ℕ) => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have kb : PolyRaw fun p : (Input × Entry) × (ℕ × ℕ) => p.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have succ {γ : Type} [MetaMathlibExt.BitstringEncoding γ] {f : γ → ℕ} (hf : PolyRaw f) :
      PolyRaw fun x => f x + 1 := hf.natAdd (PolyRaw.const 1)
  have half {γ : Type} [MetaMathlibExt.BitstringEncoding γ] {f : γ → ℕ} (hf : PolyRaw f) :
      PolyRaw fun x => (f x - 1) / 2 := (hf.natSub (PolyRaw.const 1)).natDiv (PolyRaw.const 2)
  have twice {γ : Type} [MetaMathlibExt.BitstringEncoding γ] {f : γ → ℕ} (hf : PolyRaw f) :
      PolyRaw fun x => 2 * f x := (PolyRaw.const 2).natMul hf
  refine hwf.and (hcover.and (RawPred.forall hL ?_))
  refine ((RawPred.lt er (PolyRaw.fst.comp hrows)).and
    (RawPred.lt ec (PolyRaw.fst.comp hcols))).and (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))
  · exact RawPred.exists hK' ((RawPred.eq ea'' ka).and (RawPred.eq eb'' kb))
  · exact RawPred.exists hL' ((RawPred.eq (succ (fr.natAdd er')) ea').and
      ((RawPred.eq (succ (fc.natAdd ec')) eb').and ((RawPred.eq fa ea').and (RawPred.eq fb eb'))))
  · exact ((RawPred.eq er (half ea)).and (RawPred.eq ec (half eb))).or (RawPred.exists hL'
      ((((RawPred.eq er' fr).and ((RawPred.eq (succ ec') fc).or (RawPred.eq (succ fc) ec'))).or
        ((RawPred.eq ec' fc).and ((RawPred.eq (succ er') fr).or (RawPred.eq (succ fr) er')))).and
          (((RawPred.eq fa ea').and (RawPred.eq fb eb')).and (RawPred.lt fl el'))))
  · exact RawPred.forall hL' ((((RawPred.eq fr er').and (RawPred.eq fc ec')).not).or
      (((RawPred.eq fa ea').and (RawPred.eq fb eb')).and (RawPred.eq fl el')))
  · exact RawPred.forall hK' ((((((RawPred.lt (twice er'') (succ ka))).and
      (RawPred.lt ka ((twice er'').natAdd (PolyRaw.const 3)))).and
        ((RawPred.lt (twice ec'') (succ kb)).and
          (RawPred.lt kb ((twice ec'').natAdd (PolyRaw.const 3))))).not).or
            ((RawPred.eq ea'' ka).and (RawPred.eq eb'' kb)))

open Classical in
/-- The verifier on a pair `(x, w)` of bit strings: it decodes `x` as a puzzle and `w` as a
certificate and checks the certificate; it rejects when decoding fails. -/
private noncomputable def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) (delimit q.1 ++ q.2)).elim false fun p => decide (Valid p.1 p.2)

private theorem polyVerifier : IsPolyTime verifier := by
  have hc : PolyCanonical Input :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyCanonical_list (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat) (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
          polyCanonical_nat) polyCanonical_nat)))
  have hd : PolyDecodable Input :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_list (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat) (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat) polyDecodable_nat)))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
      (PolyRaw.decodeElim hc hd raw_valid false)) fun q => ?_
  simp only [verifier, PolyRaw.encode_prod, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit, StreamScan.unframeBits_encode]

/-- The encoding of a certificate with one entry per cell and bounded numbers is short. -/
private theorem length_certificate_le {x : List Bool} {i : SpiralGalaxiesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {L : List Entry}
    (hlen : L.length = rows i * cols i)
    (hb : ∀ e ∈ L, (e.1.1 < rows i ∧ e.1.2 < cols i) ∧
      (e.2.1.1 ≤ 2 * rows i ∧ e.2.1.2 ≤ 2 * cols i) ∧ e.2.2 ≤ rows i * cols i) :
    (bitEncode L).length ≤ x.length * (26 * x.length + 13) := by
  have hcells : (2 * rows i + 1) * (2 * cols i + 1) ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
    rw [List.map_congr_left (g := fun _ => 2 * cols i + 1)
      (fun row hrow => by rw [h₅ row hrow]; unfold cols; omega)] at h
    rw [List.map_const', List.sum_replicate, smul_eq_mul] at h
    rwa [show 2 * rows i + 1 = i.length by unfold rows; omega]
  have hs {k : ℕ} (hk : k ≤ x.length) : (bitEncode k).length ≤ x.length := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
  have hentry : ∀ e ∈ L, (bitEncode e).length ≤ 13 * x.length + 6 := by
    intro e he
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hb e he
    have e₁ := hs (k := e.1.1) (by nlinarith)
    have e₂ := hs (k := e.1.2) (by nlinarith)
    have e₃ := hs (k := e.2.1.1) (by nlinarith)
    have e₄ := hs (k := e.2.1.2) (by nlinarith)
    have e₅ := hs (k := e.2.2) (by nlinarith)
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  exact (length_encode_list_le _ L hentry).trans (Nat.mul_le_mul (by nlinarith) (by omega))

/-- **SPIRAL GALAXIES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time.

Source: derived here. -/
public theorem spiralGalaxies_mem_NP : spiralGalaxiesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 26 * Polynomial.X + Polynomial.C 13), verifier,
    polyVerifier, fun x => ?_⟩
  -- `delimit x ++ w` decodes as a puzzle and a certificate when `x` and `w` decode
  have hpair (w : List Bool) : bitDecode (α := Input) (delimit x ++ w) =
      (bitDecode x).bind fun i => (bitDecode w).map fun L => (i, L) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  cases hx : bitDecode (α := SpiralGalaxiesInstance) x with
  | none => simp [spiralGalaxiesDec, hx, verifier, hpair]
  | some i =>
    simp only [spiralGalaxiesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, hv, hlen, hb⟩ := complete hw hf
      refine ⟨bitEncode L, by simpa using length_certificate_le hx hw hlen hb, ?_⟩
      simpa [verifier, hpair, hx] using hv
    · rintro ⟨w, -, hv⟩
      cases hT : bitDecode (α := List Entry) w with
      | none => simp [verifier, hpair, hx, hT] at hv
      | some L => exact sound (by simpa [verifier, hpair, hx, hT] using hv)

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies
