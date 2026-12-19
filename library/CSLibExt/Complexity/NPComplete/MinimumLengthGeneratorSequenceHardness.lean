/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to MINIMUM LENGTH GENERATOR SEQUENCE

Reduce from the loop-free graphs produced by the SAT-to-3-colouring reduction. Each
vertex and each edge gets a choice of three generators, one per colour. Each generator
swaps disjoint pairs of points. A private pair per group forces exactly one choice
within the length budget. Three more pairs per edge require its endpoints and the
edge itself to use all three colours. The target swaps every pair.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize polyEncode)

/-! ## Disjoint transpositions -/

private abbrev Bits := List Bool
private abbrev Pick := ℕ × Fin 3
private abbrev Test := Pick → Bool

private def block (i : ℕ) (b : Bool) : List ℕ :=
  if b then [2 * i + 1, 2 * i] else [2 * i, 2 * i + 1]

private def row (bs : Bits) : List ℕ :=
  (List.range bs.length).flatMap fun i => block i (bs.getD i false)

private theorem row_spec (bs : Bits) :
    (row bs).Perm (List.range (2 * bs.length)) ∧
    ∀ i < bs.length, ∀ b < 2, apply (row bs) (2 * i + b) =
      2 * i + (if bs.getD i false then 1 - b else b) := by
  suffices h : ∀ n, let r := (List.range n).flatMap fun i => block i (bs.getD i false)
      r.Perm (List.range (2 * n)) ∧ ∀ i < n, ∀ b < 2, apply r (2 * i + b) =
        2 * i + (if bs.getD i false then 1 - b else b) from h bs.length
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let r := (List.range n).flatMap fun i => block i (bs.getD i false)
    have hr : r.length = 2 * n := ih.1.length_eq.trans List.length_range
    simp only [List.range_succ (n := n), List.flatMap_append, List.flatMap_singleton]
    constructor
    · rw [Nat.mul_succ, List.range_add]
      apply ih.1.append
      change (block n _).Perm [2 * n + 0, 2 * n + 1]
      unfold block
      split
      · exact List.Perm.swap _ _ []
      · exact List.Perm.refl _
    · intro i hi b hb
      change apply (r ++ block n _) _ = _
      simp only [apply, List.getD_eq_getElem?_getD]
      by_cases h : i < n
      · rw [List.getElem?_append_left (show 2 * i + b < r.length by omega)]
        exact ih.2 i h b hb
      · have : i = n := by omega
        subst i
        rw [List.getElem?_append_right (show r.length ≤ 2 * n + b by omega), hr,
          Nat.add_sub_cancel_left]
        rcases show b = 0 ∨ b = 1 by omega with rfl | rfl <;>
          cases bs[n]?.getD false <;> simp [block]

private def make (k : ℕ) (gs : List Pick) (ts : List Test) :
    MinimumLengthGeneratorSequenceInstance :=
  (2 * ts.length, gs.map (fun p => row (ts.map fun t => t p)),
    row (List.replicate ts.length true), List.replicate k true)

private def readPicks (gs : List Pick) (w : List ℕ) : List Pick :=
  w.map fun j => gs.getD j (0, 0)

private theorem action (k : ℕ) (gs : List Pick) (ts : List Test) (w : List ℕ)
    (hw : ∀ j ∈ w, j < gs.length) (i : ℕ) (hi : i < ts.length) (b : ℕ) (hb : b < 2) :
    product (make k gs ts) w (2 * i + b) =
      2 * i + ((b + (readPicks gs w).countP ts[i]) % 2) := by
  induction w with
  | nil => simp [product, readPicks, Nat.mod_eq_of_lt hb]
  | cons j w ih =>
    have hj := hw j (by simp)
    have hr := ih (fun l hl => hw l (by simp [hl]))
    let p := gs[j]
    let bs := ts.map fun t => t p
    change apply ((gs.map fun p => row (ts.map fun t => t p)).getD j [])
      (product (make k gs ts) w (2 * i + b)) = _
    rw [hr, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    have hi' : i < bs.length := by simpa [bs]
    rw [(row_spec bs).2 i hi' _ (by omega), List.getD_eq_getElem bs false hi']
    simp only [bs, List.getElem_map, p, readPicks, List.map_cons, List.countP_cons,
      List.getD_eq_getElem gs _ hj]
    split <;> omega

private theorem target_action (k : ℕ) (gs : List Pick) (ts : List Test)
    (i : ℕ) (hi : i < ts.length) (b : ℕ) (hb : b < 2) :
    apply (make k gs ts).2.2.1 (2 * i + b) = 2 * i + (1 - b) := by
  have h : i < (List.replicate ts.length true).length := by simpa
  rw [make, (row_spec _).2 i h b hb, List.getD_eq_getElem _ _ h, List.getElem_replicate]
  rfl

private theorem encodePicks (gs ps : List Pick) (h : ps ⊆ gs) :
    ∃ w : List ℕ, (∀ j ∈ w, j < gs.length) ∧ readPicks gs w = ps := by
  induction ps with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons p ps ih =>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (h (List.mem_cons_self ..))
    obtain ⟨w, hw, he⟩ := ih (fun _ ha => h (List.mem_cons_of_mem _ ha))
    refine ⟨j :: w, List.forall_mem_cons.mpr ⟨hj, hw⟩, ?_⟩
    change gs.getD j (0, 0) :: readPicks gs w = _
    rw [List.getD_eq_getElem gs _ hj, he]

private theorem make_yes {k : ℕ} {gs : List Pick} {ts : List Test} (hk : 0 < k)
    (ps : List Pick) (hs : ps ⊆ gs) (hl : ps.length ≤ k)
    (ht : ∀ t ∈ ts, ps.countP t = 1) :
    WellFormed (make k gs ts) ∧ MinimumLengthGeneratorSequenceFeasible (make k gs ts) := by
  obtain ⟨w, hw, rfl⟩ := encodePicks gs ps hs
  have hg : Generates (make k gs ts) w := by
    refine ⟨by simpa [make] using hw, ?_⟩
    intro x hx
    change x < 2 * ts.length at hx
    obtain ⟨i, hi, b, hb, rfl⟩ : ∃ i < ts.length, ∃ b < 2, x = 2 * i + b :=
      ⟨x / 2, by omega, x % 2, by omega, by omega⟩
    rw [action k gs ts w hw i hi b hb, target_action k gs ts i hi b hb,
      ht _ (List.getElem_mem hi)]
    omega
  refine ⟨⟨?_, ?_, ⟨w, hg⟩, ?_, ?_⟩, ⟨w, by simpa [readPicks, make] using hl, hg⟩⟩
  · intro g hg'
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg'
    simpa [make] using (row_spec (ts.map fun t => t p)).1
  · simpa [make] using (row_spec (List.replicate ts.length true)).1
  · simp [make, hk.ne']
  · simp [make]

private theorem make_cover {k : ℕ} {gs : List Pick} {ts : List Test}
    (h : MinimumLengthGeneratorSequenceFeasible (make k gs ts)) :
    ∃ ps : List Pick, ps.length ≤ k ∧ ∀ t ∈ ts, ∃ p ∈ ps, t p = true := by
  obtain ⟨w, hl, hw, ha⟩ := h
  refine ⟨readPicks gs w, by simpa [readPicks, make] using hl, ?_⟩
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  have h0 := ha (2 * i + 0) (by change _ < 2 * ts.length; omega)
  rw [action k gs ts w (by simpa [make] using hw) i hi 0 (by decide),
    target_action k gs ts i hi 0 (by decide)] at h0
  exact List.countP_pos_iff.mp (by omega)

/-! ## The colouring gadget -/

private abbrev Edges := List (ℕ × ℕ)

-- Keep group n as a dummy vertex so even an empty graph has positive budget.
private def budget (n : ℕ) (es : Edges) := n + 1 + es.length

private def choices (k : ℕ) : List Pick :=
  (List.range k).flatMap fun i => [(i, 0), (i, 1), (i, 2)]

private def marker (i : ℕ) : Test := fun p => decide (p.1 = i)

private def edgeTest (e : ℕ × ℕ) (j : ℕ) (c : Fin 3) : Test := fun p =>
  decide (p.2 = c) && (decide (p.1 = e.1) || decide (p.1 = e.2) || decide (p.1 = j))

private def tests (n : ℕ) (es : Edges) : List Test :=
  (List.range (budget n es)).map marker ++
    (List.range es.length).flatMap fun i =>
      let t := edgeTest (es.getD i (0, 0)) (n + 1 + i)
      [t 0, t 1, t 2]

private def gadget (n : ℕ) (es : Edges) :=
  make (budget n es) (choices (budget n es)) (tests n es)

private theorem test_cases (n : ℕ) (es : Edges) (t : Test) :
    t ∈ tests n es ↔ (∃ i < budget n es, marker i = t) ∨
      ∃ i, ∃ hi : i < es.length, ∃ c, edgeTest es[i] (n + 1 + i) c = t := by
  simp only [tests, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  apply or_congr_right
  apply exists_congr
  intro i
  constructor
  · rintro ⟨hi, h⟩
    rw [List.getD_eq_getElem _ _ hi] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨hi, 0, rfl⟩
    · exact ⟨hi, 1, rfl⟩
    · exact ⟨hi, 2, rfl⟩
  · rintro ⟨hi, c, rfl⟩
    refine ⟨hi, ?_⟩
    rw [List.getD_eq_getElem _ _ hi]
    fin_cases c <;> simp

private theorem count_single (k : ℕ) (f : ℕ → Fin 3) (t : Test) (j : ℕ) (hj : j < k)
    (h : ∀ i, t (i, f i) = true ↔ i = j) :
    ((List.range k).map fun i => (i, f i)).countP t = 1 := by
  rw [List.countP_map, List.countP_eq_length_filter]
  let l := (List.range k).filter (fun i => t (i, f i))
  have hl : ∀ i, i ∈ l ↔ i = j := by
    intro i
    simp [l, h]
    omega
  have hd : l.Nodup := List.nodup_range.filter _
  have hp : l.Perm [j] := (hd.subperm (by simp [List.subset_def, hl])).perm_of_length_le
    (List.nodup_singleton j |>.length_le_of_subset (by simp [hl]))
  exact hp.length_eq

private theorem third_colour : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ d : Fin 3,
    (a = d ∧ b ≠ d ∧ c ≠ d) ∨ (a ≠ d ∧ b = d ∧ c ≠ d) ∨ (a ≠ d ∧ b ≠ d ∧ c = d) := by
  decide

private theorem gadget_yes (n : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f : ℕ → Fin 3) (hf : ColProper f es) :
    WellFormed (gadget n es) ∧ MinimumLengthGeneratorSequenceFeasible (gadget n es) := by
  have ht (i : ℕ) (hi : i < es.length) :=
    third_colour _ _ (hf es[i] (List.getElem_mem hi))
  choose! g hg using ht
  let col (j : ℕ) := if j < n + 1 then f j else g (j - (n + 1))
  apply make_yes (by unfold budget; omega) ((List.range (budget n es)).map fun j => (j, col j))
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    apply List.mem_flatMap.mpr
    refine ⟨j, hj, ?_⟩
    generalize col j = c
    fin_cases c <;> simp
  · simp
  intro t h
  rcases (test_cases n es t).mp h with ⟨j, hj, rfl⟩ | ⟨i, hi, d, rfl⟩
  · exact count_single _ _ _ j hj (by simp [marker])
  obtain ⟨hu, hv, _⟩ := hb _ (List.getElem_mem hi)
  have hcol : col es[i].1 = f es[i].1 := ite_eq_left (by omega)
  have hcol' : col es[i].2 = f es[i].2 := ite_eq_left (by omega)
  have haux : col (n + 1 + i) = g i := by
    unfold col
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have unique (x : ℕ) (hx : x < budget n es) (hd : col x = d)
      (he : x = es[i].1 ∨ x = es[i].2 ∨ x = n + 1 + i)
      (honly : ∀ y, col y = d → (y = es[i].1 ∨ y = es[i].2 ∨ y = n + 1 + i) → y = x) :
      ((List.range (budget n es)).map fun j => (j, col j)).countP
        (edgeTest es[i] (n + 1 + i) d) = 1 := by
    apply count_single _ _ _ x hx
    intro y
    simp only [edgeTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    exact ⟨fun h => honly y h.1 h.2, by rintro rfl; exact ⟨hd, he⟩⟩
  rcases hg i hi d with ⟨ha, hb', hc⟩ | ⟨ha, hb', hc⟩ | ⟨ha, hb', hc⟩
  · apply unique es[i].1 (by unfold budget; omega) (hcol.trans ha) (Or.inl rfl)
    rintro _ h (rfl | rfl | rfl) <;> simp_all only [ne_eq, not_true_eq_false]
  · apply unique es[i].2 (by unfold budget; omega) (hcol'.trans hb') (Or.inr (Or.inl rfl))
    rintro _ h (rfl | rfl | rfl) <;> simp_all only [ne_eq, not_true_eq_false]
  · apply unique (n + 1 + i) (by unfold budget; omega) (haux.trans hc) (Or.inr (Or.inr rfl))
    rintro _ h (rfl | rfl | rfl) <;> simp_all only [ne_eq, not_true_eq_false]

private theorem gadget_sound (n : ℕ) (es : Edges)
    (h : MinimumLengthGeneratorSequenceFeasible (gadget n es)) : ∃ f, ColProper f es := by
  obtain ⟨ps, hl, ht⟩ := make_cover h
  have hm (i : ℕ) (hi : i < budget n es) : ∃ p ∈ ps, p.1 = i := by
    simpa only [marker, decide_eq_true_eq] using
      ht (marker i) ((test_cases n es _).mpr (Or.inl ⟨i, hi, rfl⟩))
  have hsub : List.range (budget n es) ⊆ ps.map Prod.fst := fun _ hi =>
    List.mem_map.mpr (hm _ (List.mem_range.mp hi))
  have hperm := (List.nodup_range.subperm hsub).perm_of_length_le (by simpa using hl)
  have hd := hperm.nodup List.nodup_range
  choose! pick hp he using hm
  let f (i : ℕ) := (pick i).2
  have hcol (p : Pick) (hmem : p ∈ ps) : f p.1 = p.2 := by
    have hp' := List.mem_range.mp (hperm.mem_iff.mpr (List.mem_map.mpr ⟨p, hmem, rfl⟩))
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hd (hp _ hp') hmem (he _ hp'))
  refine ⟨f, ?_⟩
  intro e he'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'
  intro heq
  have exists_other : ∀ a b : Fin 3, ∃ d, a ≠ d ∧ b ≠ d := by decide
  obtain ⟨d, h₁, h₂⟩ := exists_other (f es[i].2) (f (n + 1 + i))
  obtain ⟨p, hmem, htest⟩ := ht _ ((test_cases n es _).mpr (Or.inr ⟨i, hi, d, rfl⟩))
  simp only [edgeTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htest
  have hpd := (hcol p hmem).trans htest.1
  rcases htest.2 with (hx | hx) | hx
  · rw [hx, heq] at hpd; contradiction
  · rw [hx] at hpd; contradiction
  · rw [hx] at hpd; contradiction

/-! ## Polynomial-time concatenation over a unary range

A loop prepends the block for each index in descending order. For a block machine
with output bound `q`, a context of length `m` carries `m * q(m)` padding bits.
Shortening the unary index frees at least the length of the next block. Thus the
loop can reject growing steps on arbitrary states without affecting any run we need.
-/

private def unary (n : ℕ) : Bits := List.replicate n true

private def ctx (x : Bits) (i : ℕ) := delimit (unary i) ++ x

private def padded (q : Polynomial ℕ) (u acc : Bits) : Bits :=
  delimit u ++ (delimit (List.replicate (u.length * q.eval u.length) false) ++ acc)

private def previous (s : Bits) : Bits :=
  delimit (firstFrame (firstFrame s)).tail ++ afterFrame (firstFrame s)

private def advance (q : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  padded q (previous s) (f (previous s) ++ afterFrame (afterFrame s))

private def step (q : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame (firstFrame s)).isEmpty then s
  else if decide ((advance q f s).length ≤ s.length) then advance q f s else s

private theorem polyPadded {u acc : Bits → Bits} (q : Polynomial ℕ)
    (hu : IsPolyTime u) (ha : IsPolyTime acc) :
    IsPolyTime (fun s => padded q (u s) (acc s)) := by
  have h := hu.comp (polySize (Polynomial.X * q))
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Function.comp_def] at h
  exact polyPack hu (polyPack h ha)

private theorem polyStep (q : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (step q f) := by
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hh := polyFirstFrame.comp polyFirstFrame
  have hp : IsPolyTime previous :=
    polyPack (hh.comp polyTail) (polyFirstFrame.comp polyAfterFrame)
  have ha : IsPolyTime (advance q f) :=
    polyPadded q hp (polyAppend (hp.comp hf) (polyAfterFrame.comp polyAfterFrame))
  exact polyIte (hh.comp polyIsEmpty) hi (polyIte ((polyPair hi ha).comp polyLengthLe) ha hi)

private theorem step_next {q : Polynomial ℕ} {f : Bits → Bits}
    (hq : ∀ u, (f u).length ≤ q.eval u.length) (x acc : Bits) (i : ℕ) :
    step q f (padded q (ctx x (i + 1)) acc) =
      padded q (ctx x i) (f (ctx x i) ++ acc) := by
  have hp : previous (padded q (ctx x (i + 1)) acc) = ctx x i := by
    simp only [previous, padded, ctx, firstFrame_delimit, afterFrame_delimit, unary,
      List.replicate_succ, List.tail_cons]
  have ha : advance q f (padded q (ctx x (i + 1)) acc) =
      padded q (ctx x i) (f (ctx x i) ++ acc) := by
    rw [advance, hp]
    simp only [padded, afterFrame_delimit]
  have hs : (ctx x i).length + 1 ≤ (ctx x (i + 1)).length := by
    simp only [ctx, unary, List.length_append, length_delimit, List.length_replicate]
    omega
  have bound := Nat.mul_le_mul hs (TM2Composition.eval_mono q (Nat.le_of_succ_le hs))
  rw [Nat.succ_mul] at bound
  have hl : (padded q (ctx x i) (f (ctx x i) ++ acc)).length ≤
      (padded q (ctx x (i + 1)) acc).length := by
    have := hq (ctx x i)
    simp only [padded, List.length_append, length_delimit, List.length_replicate]
    omega
  have hn : (firstFrame (firstFrame (padded q (ctx x (i + 1)) acc))).isEmpty = false := by
    simp only [padded, ctx, firstFrame_delimit, unary, List.replicate_succ, List.isEmpty_cons]
  simp only [step, hn, Bool.false_eq_true, ↓reduceIte, ha, hl, decide_true]

private theorem run_range {q : Polynomial ℕ} {f : Bits → Bits}
    (hq : ∀ u, (f u).length ≤ q.eval u.length) (x : Bits) (k i : ℕ) (hi : i ≤ k) (acc : Bits) :
    (step q f)^[k] (padded q (ctx x i) acc) =
      padded q (ctx x 0) (((List.range i).flatMap fun j => f (ctx x j)) ++ acc) := by
  induction k generalizing i acc with
  | zero => simp [show i = 0 by omega]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases i with
    | zero =>
      have h : step q f (padded q (ctx x 0) acc) = padded q (ctx x 0) acc := by
        simp only [step, padded, ctx, firstFrame_delimit, unary, List.replicate_zero,
          List.isEmpty_nil, ↓reduceIte]
      rw [h, ih 0 (by omega)]
    | succ i =>
      rw [step_next hq, ih i (by omega), List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]

-- A machine only has to compute the specified output on the given family of inputs.
private def Emits {α β : Type} [BitstringEncoding β] (d : α → Bits) (v : α → β) : Prop :=
  ∃ f : Bits → β, IsPolyTime f ∧ ∀ a, f (d a) = v a

private def bindIdx {α : Type} (d : α → Bits) (z : α × ℕ) : Bits := ctx (d z.1) z.2

variable {α β : Type} {d : α → Bits}

private theorem emitRange {n : α → ℕ} {body : α × ℕ → Bits}
    (hn : Emits d (fun a => unary (n a))) (hb : Emits (bindIdx d) body) :
    Emits d (fun a => (List.range (n a)).flatMap fun i => body (a, i)) := by
  obtain ⟨f, hf, he⟩ := hb
  obtain ⟨g, hg, hg'⟩ := hn
  obtain ⟨q, hq⟩ := hf.length_bound
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hinit := polyPadded q (polyPack hg hid) (polyConst [])
  have hloop := (polyStep q hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · omega
    split
    · rename_i h
      have := of_decide_eq_true h
      omega
    · omega)
  refine ⟨_, (hinit.comp hloop).comp (polyAfterFrame.comp polyAfterFrame), fun a => ?_⟩
  simp only [Function.comp_apply, hg']
  have hl : n a ≤ (bitEncode (padded q (ctx (d a) (n a)) [])).length + 1 := by
    simp only [length_bitEncode_bits, padded, List.length_append, length_delimit, ctx,
      unary, List.length_replicate]
    omega
  let s := padded q (ctx (d a) (n a)) []
  change afterFrame (afterFrame ((step q f)^[(bitEncode s).length + 1] s)) = _
  unfold s
  rw [run_range hq (d a) _ _ hl]
  have hm : (fun j => f (ctx (d a) j)) = (fun j => body (a, j)) := funext fun j => he (a, j)
  simp only [padded, afterFrame_delimit, List.append_nil, hm]

/-! ## Building permutation tables on bit strings -/

private theorem Emits.post [BitstringEncoding β] {γ : Type} [BitstringEncoding γ]
    {v : α → β} {g : β → γ} (hv : Emits d v) (hg : IsPolyTime g) :
    Emits d (fun a => g (v a)) := by
  obtain ⟨f, hf, he⟩ := hv
  exact ⟨_, hf.comp hg, fun a => by simp only [Function.comp_apply, he]⟩

private theorem Emits.liftIdx [BitstringEncoding β] {v : α → β} (hv : Emits d v) :
    Emits (bindIdx d) (fun z => v z.1) := by
  obtain ⟨f, hf, he⟩ := hv
  exact ⟨_, polyAfterFrame.comp hf, fun z => by simp [bindIdx, ctx, he]⟩

private theorem emitIndex (d : α → Bits) : Emits (bindIdx d) (fun z => unary z.2) :=
  ⟨_, polyFirstFrame, fun z => by simp [bindIdx, ctx]⟩

private theorem emitConst (x : Bits) : Emits d (fun _ => x) := ⟨_, polyConst x, fun _ => rfl⟩

private theorem Emits.append {u v : α → Bits} (hu : Emits d u) (hv : Emits d v) :
    Emits d (fun a => u a ++ v a) := by
  obtain ⟨f, hf, he⟩ := hu
  obtain ⟨g, hg, he'⟩ := hv
  exact ⟨_, polyAppend hf hg, fun a => by rw [he, he']⟩

private theorem Emits.pack {u v : α → Bits} (hu : Emits d u) (hv : Emits d v) :
    Emits d (fun a => delimit (u a) ++ v a) := (hu.post polyDelimit).append hv

private theorem Emits.add {m n : α → ℕ} (hm : Emits d (fun a => unary (m a)))
    (hn : Emits d (fun a => unary (n a))) : Emits d (fun a => unary (m a + n a)) := by
  simpa only [unary, List.replicate_add] using hm.append hn

private theorem Emits.twice {n : α → ℕ} (hn : Emits d (fun a => unary (n a))) :
    Emits d (fun a => unary (2 * n a)) := by simpa only [two_mul] using hn.add hn

private theorem Emits.size {v : α → Bits} (hv : Emits d v) :
    Emits d (fun a => unary (v a).length) := by
  let write := fun (_ : Unit) (_ : Bool) => ((), [true])
  have he (x : Bits) : scan write (fun _ => []) () x = unary x.length := by
    induction x with
    | nil => rfl
    | cons b x ih => simp only [scan, write, ih, List.length_cons, unary, List.replicate_succ]; rfl
  simpa only [he] using hv.post (polyScan write (fun _ => []) ())

-- Use the raw (not framed) mode of the library's unary-to-binary machine.
private theorem Emits.binary {n : α → ℕ} (hn : Emits d (fun a => unary (n a))) :
    Emits d (fun a => encodeNat (n a)) := by
  have h : IsPolyTime (fun s : Bits => encodeNat s.length) := by
    refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
      (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl ?_
    intro x
    let input := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
      (x.map fun _ => EmitSS.U)
    obtain ⟨b, S', run, out, _⟩ := UnaryNat.run_raw x.length [] false input
      (by simp [input, TM2Program.cnt]) (by simp [input]) (by simp [input]) (by simp [input])
      (by simp [input])
    refine ⟨b, S', ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      exact run
    · change S' .O = List.map id _
      simpa using out
  simpa only [unary, List.length_replicate] using hn.post h

private theorem Emits.equal {m n : α → ℕ} (hm : Emits d (fun a => unary (m a)))
    (hn : Emits d (fun a => unary (n a))) : Emits d (fun a => decide (m a = n a)) := by
  obtain ⟨f, hf, he⟩ := hm.binary
  obtain ⟨g, hg, he'⟩ := hn.binary
  exact ⟨_, polyNatEq hf hg, fun a => by simp only [he, he', decode_encodeNat]⟩

private theorem Emits.combine {p q : α → Bool} (hp : Emits d p) (op : Bool → Bool → Bool)
    (hq : Emits d q) : Emits d (fun a => op (p a) (q a)) := by
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨g, hg, he'⟩ := hq
  exact ⟨_, hf.combine op hg, fun a => by rw [he, he']⟩

private theorem Emits.cond {p : α → Bool} {u v : α → Bits} (hp : Emits d p)
    (hu : Emits d u) (hv : Emits d v) : Emits d (fun a => if p a then u a else v a) := by
  obtain ⟨f, hf, he⟩ := hu
  obtain ⟨g, hg, he'⟩ := hv
  obtain ⟨b, hb, hb'⟩ := hp
  exact ⟨_, polyIte hb hf hg, fun a => by simp only [hb', he, he']⟩

private theorem Emits.atFrame {n : α → ℕ} {frames : α → List Bits}
    (hs : Emits d (fun a => ((frames a).map delimit).flatten))
    (hn : Emits d (fun a => unary (n a))) :
    Emits d (fun a => (frames a).getD (n a) []) := by
  obtain ⟨f, hf, he⟩ := hs
  obtain ⟨g, hg, he'⟩ := hn.binary
  exact ⟨_, polyFrameAt hg hf, fun a => by
    simp only [he, he', frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]⟩

private theorem Emits.bitAt {n : α → ℕ} {bs : α → Bits} (hs : Emits d bs)
    (hn : Emits d (fun a => unary (n a))) : Emits d (fun a => (bs a).getD (n a) false) := by
  have h : Emits d (fun a => (((bs a).map (fun b => [b])).map delimit).flatten) :=
    hs.post polyEncode
  obtain ⟨f, hf, he⟩ := h.atFrame hn
  refine ⟨_, polyHead hf, fun a => ?_⟩
  simp only [he, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (bs a)[n a]? <;> rfl

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem emitRow {bs : α → Bits} (hs : Emits d bs) :
    Emits d (fun a => bitEncode (row (bs a))) := by
  simp only [row, bitEncode_eq_flatMap, List.flatMap_assoc]
  refine emitRange (body := fun z => (block z.2 ((bs z.1).getD z.2 false)).flatMap
    fun x => delimit (bitEncode x)) hs.size ?_
  have hi := (emitIndex d).twice
  have hj := hi.add (emitConst (unary 1))
  have h₀ := hi.binary.post polyDelimit
  have h₁ := hj.binary.post polyDelimit
  have hc := (hs.liftIdx.bitAt (emitIndex d)).cond (h₁.append h₀) (h₀.append h₁)
  convert hc using 1
  funext z
  unfold block
  split <;> simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] <;> rfl

/-! ## Reading a graph and emitting the gadget -/

private def payload (e : ℕ × ℕ) := delimit (unary e.1) ++ unary e.2

private def edgeFrames (es : Edges) := ((es.map payload).map delimit).flatten

-- The three states read the vertex count, then alternately the two endpoints.
private def frameStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, true])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, true])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, true])
  | some true, false => (some false, [false])

private def reframe := scan frameStep (fun _ => [])

private theorem reframe_edge (u v : ℕ) (r : Bits) :
    reframe (some false) (unary u ++ false :: (unary v ++ false :: r)) =
      delimit (payload (u, v)) ++ reframe (some false) r := by
  have second (m : ℕ) : reframe (some true) (unary m ++ false :: r) =
      delimit (unary m) ++ reframe (some false) r := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change true :: true :: reframe (some true) (unary m ++ false :: r) = _
      rw [ih]
      rfl
  induction u with
  | zero =>
    change true :: false :: reframe (some true) (unary v ++ false :: r) = _
    rw [second]
    rfl
  | succ u ih =>
    change true :: true :: true :: true :: reframe (some false)
      (unary u ++ false :: (unary v ++ false :: r)) = _
    rw [ih]
    rfl

private theorem reframe_correct (n : ℕ) (es : Edges) :
    reframe none (encodeE n es) = delimit (unary n) ++ edgeFrames es := by
  have he : reframe (some false) (edgeBits es) = edgeFrames es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append] at *
      rw [show List.replicate e.1 true = unary e.1 from rfl,
        show List.replicate e.2 true = unary e.2 from rfl, reframe_edge, ih]
      rfl
  induction n with
  | zero =>
    change false :: reframe (some false) (edgeBits es) = _
    rw [he]
    rfl
  | succ n ih =>
    change true :: true :: reframe none (encodeE n es) = _
    rw [ih]
    rfl

variable {n j : α → ℕ} {es : α → Edges}

private theorem edgeCount (he : Emits d (fun a => edgeFrames (es a))) :
    Emits d (fun a => unary (es a).length) := by
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  simpa only [edgeFrames, marks_frames, List.length_map, List.flatten_replicate_singleton,
    unary] using he.post hm

private theorem endpoints (he : Emits d (fun a => edgeFrames (es a))) :
    Emits (bindIdx d) (fun z => unary ((es z.1).getD z.2 (0, 0)).1) ∧
    Emits (bindIdx d) (fun z => unary ((es z.1).getD z.2 (0, 0)).2) := by
  have h := Emits.atFrame (frames := fun z => (es z.1).map payload) he.liftIdx (emitIndex d)
  constructor
  · convert h.post polyFirstFrame using 1
    funext z
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (es z.1)[z.2]? with
    | none => rfl
    | some e => exact (firstFrame_delimit _ _).symm
  · convert h.post polyAfterFrame using 1
    funext z
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (es z.1)[z.2]? with
    | none => rfl
    | some e => exact (afterFrame_delimit _ _).symm

private theorem flags (hn : Emits d (fun a => unary (n a)))
    (he : Emits d (fun a => edgeFrames (es a))) (hj : Emits d (fun a => unary (j a)))
    (c : Fin 3) : Emits d (fun a => (tests (n a) (es a)).map fun t => t (j a, c)) := by
  have hv := hn.add (emitConst (unary 1))
  have hk := hv.add (edgeCount he)
  have markers := emitRange (body := fun z => [marker z.2 (j z.1, c)]) hk
    ((hj.liftIdx.equal (emitIndex d)).post isPolyTime_singleton)
  have hm : Emits d (fun a => (List.range (budget (n a) (es a))).map
      fun i => marker i (j a, c)) := by
    convert markers using 1
    funext a
    unfold budget
    generalize n a + 1 + (es a).length = k
    induction List.range k <;> simp_all only [List.map_nil, List.flatMap_nil, List.map_cons,
      List.flatMap_cons, List.singleton_append]
  obtain ⟨hu, hw⟩ := endpoints he
  have hh := ((hj.liftIdx.equal hu).combine Bool.or (hj.liftIdx.equal hw)).combine Bool.or
    (hj.liftIdx.equal (hv.liftIdx.add (emitIndex d)))
  let cell (z : α × ℕ) (b : Fin 3) :=
    edgeTest ((es z.1).getD z.2 (0, 0)) (n z.1 + 1 + z.2) b (j z.1, c)
  have hcell (b : Fin 3) : Emits (bindIdx d) (fun z => [cell z b]) := by
    have hconst : Emits (bindIdx d) (fun _ => decide (c = b)) :=
      ⟨_, polyHead (polyConst [decide (c = b)]), fun _ => rfl⟩
    exact (hconst.combine Bool.and hh).post isPolyTime_singleton
  have hs := emitRange (body := fun z => [cell z 0, cell z 1, cell z 2]) (edgeCount he)
    ((hcell 0).append ((hcell 1).append (hcell 2)))
  simpa only [tests, List.map_append, List.map_map, Function.comp_def, List.map_flatMap,
    List.map_cons, List.map_nil, cell] using hm.append hs

private theorem emitGadget (hn : Emits d (fun a => unary (n a)))
    (he : Emits d (fun a => edgeFrames (es a))) :
    Emits d (fun a => bitEncode (gadget (n a) (es a))) := by
  have hk := (hn.add (emitConst (unary 1))).add (edgeCount he)
  let gen (a : α) (p : Pick) := row ((tests (n a) (es a)).map fun t => t p)
  have one (c : Fin 3) : Emits (bindIdx d) (fun z => delimit (bitEncode (gen z.1 (z.2, c)))) :=
    (emitRow (flags hn.liftIdx he.liftIdx (emitIndex d) c)).post polyDelimit
  have all := emitRange (body := fun z => delimit (bitEncode (gen z.1 (z.2, 0))) ++
    (delimit (bitEncode (gen z.1 (z.2, 1))) ++ delimit (bitEncode (gen z.1 (z.2, 2)))))
    hk ((one 0).append ((one 1).append (one 2)))
  have hgens : Emits d (fun a => bitEncode ((choices (budget (n a) (es a))).map (gen a))) := by
    simpa only [budget, choices, bitEncode_eq_flatMap, List.flatMap_map, List.flatMap_assoc,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] using all
  have hsize : Emits d (fun a => unary (tests (n a) (es a)).length) := by
    simpa only [List.length_map] using (flags hn he hn 0).size
  exact hsize.twice.binary.pack (hgens.pack ((emitRow hsize).pack (hk.post polyEncode)))

private theorem machine : Emits (fun z : ℕ × Edges => encodeE z.1 z.2)
    (fun z => bitEncode (gadget z.1 z.2)) := by
  have h : Emits (fun z : ℕ × Edges => encodeE z.1 z.2)
      (fun z => delimit (unary z.1) ++ edgeFrames z.2) :=
    ⟨_, polyScan frameStep (fun _ => []) none, fun z => reframe_correct z.1 z.2⟩
  apply emitGadget (n := Prod.fst) (es := Prod.snd)
  · simpa only [firstFrame_delimit] using h.post polyFirstFrame
  · simpa only [afterFrame_delimit] using h.post polyAfterFrame

/-- **SAT reduces to MINIMUM LENGTH GENERATOR SEQUENCE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1982), problem [5]; Even and Goldreich (1981). -/
public theorem satDec_polyManyOneRed_minimumLengthGeneratorSequence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumLengthGeneratorSequenceDec := by
  obtain ⟨f, hf, he⟩ := machine
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hfe : f (encodeE n es) = bitEncode (gadget n es) := he (n, es)
  rw [Function.comp_apply, hx, hfe, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper hb]
  simp only [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun ⟨_, c, hc⟩ => gadget_yes n es hb c hc, fun h =>
    ⟨fun e h' => ⟨(hb e h').1, (hb e h').2.1⟩, gadget_sound n es h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence
