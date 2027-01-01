/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
public import CSLibExt.Computability.Complexity.DenseSAT
public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.CoverEncoding
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD

/-!
# SAT reduces to minimum DNF on an explicit list of assignments

Start with dense SAT. Make a copy of each variable at every clause position and one
extra position. Each copy has two options, one per truth value. An option covers:

* its own marker;
* a link in the cycle of copies, the current link for false and the next for true;
* the clause at this position, if this literal satisfies it.

Covering every link disallows a change from false to true around the cycle. Hence the
choices give a single truth value per variable. Every option has size at most three,
so we can explicitly list all its non-singleton subsets and use `Cover.table`.

The construction and proof here are direct; the literature credit in the statement is
for the underlying hardness result, not for this reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

open Cslib.Complexity DenseSAT Cover

public abbrev Word := List Bool

namespace Grid

private def width (w : Word) := w.length + 1
@[expose] public def count (w : Word) := (decodeCNF w).length
private def height (w : Word) := count w + 1
private def size (w : Word) := height w * width w
private def targets (w : Word) := size w + size w + count w
private def cell (w : Word) (i j : ℕ) := i + width w * j
private def nextPos (w : Word) (j : ℕ) := if j = count w then 0 else j + 1
private def link (w : Word) (i j : ℕ) (b : Bool) :=
  size w + cell w i (if b then nextPos w j else j)
private def clause (w : Word) (j : ℕ) := size w + size w + j
@[expose] public def occurs (w : Word) (i j : ℕ) (b : Bool) : Bool :=
  ((decodeCNF w)[j]?.bind fun c => c[i]?) == some (some b)

private def optionSet (w : Word) (i j : ℕ) (b : Bool) : Finset ℕ :=
  if occurs w i j b then {cell w i j, link w i j b, clause w j}
  else {cell w i j, link w i j b}

private def faces (a l c : ℕ) (p : Bool) : List (Finset ℕ) :=
  if p then [∅, {a, l}, {a, c}, {l, c}, {a, l, c}] else [∅, {a, l}]

private def pieces (w : Word) (i j : ℕ) (b : Bool) :=
  faces (cell w i j) (link w i j b) (clause w j) (occurs w i j b)

private def extra (w : Word) := (List.range (width w)).flatMap fun i =>
  (List.range (height w)).flatMap fun j => pieces w i j false ++ pieces w i j true

private def instanceOf (w : Word) := table (targets w) (size w) (extra w)

variable {w : Word} {i j x : ℕ} {b : Bool}

private theorem cell_lt (hi : i < width w) (hj : j < height w) : cell w i j < size w := by
  have h := Nat.mul_le_mul_right (width w) hj
  rw [Nat.succ_mul, Nat.mul_comm j] at h
  unfold cell size
  omega

private theorem decode_cell (hi : i < width w) (j : ℕ) :
    cell w i j % width w = i ∧ cell w i j / width w = j := by
  simp [cell, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi]

private theorem cell_eq {i' j' : ℕ} (hi : i < width w) (hi' : i' < width w)
    (h : cell w i j = cell w i' j') : i = i' ∧ j = j' := by
  have e := decode_cell hi j
  rw [h, (decode_cell hi' j').1, (decode_cell hi' j').2] at e
  exact ⟨e.1.symm, e.2.symm⟩

private theorem split_cell (hx : x < size w) :
    x % width w < width w ∧ x / width w < height w ∧ cell w (x % width w) (x / width w) = x :=
  ⟨Nat.mod_lt _ (Nat.succ_pos _), (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hx,
    Nat.mod_add_div ..⟩

private theorem next_lt (hj : j < height w) : nextPos w j < height w := by
  unfold nextPos
  unfold height at *
  split <;> omega

private theorem link_bounds (hi : i < width w) (hj : j < height w) (b : Bool) :
    size w ≤ link w i j b ∧ link w i j b < size w + size w := by
  refine ⟨Nat.le_add_right .., Nat.add_lt_add_left (cell_lt hi ?_) _⟩
  split
  · exact next_lt hj
  · exact hj

private theorem occurs_iff : occurs w i j b ↔
    ∃ c, (decodeCNF w)[j]? = some c ∧ c[i]? = some (some b) := by
  simp [occurs, Option.bind_eq_some_iff]

private theorem mem_option : x ∈ optionSet w i j b ↔
    x = cell w i j ∨ x = link w i j b ∨ x = clause w j ∧ occurs w i j b := by
  cases h : occurs w i j b <;> simp [optionSet, h]

private theorem option_bound (hi : i < width w) (hj : j < height w) (b : Bool) :
    optionSet w i j b ⊆ Finset.range (targets w) := by
  intro x hx
  rw [Finset.mem_range, targets]
  have h := cell_lt hi hj
  have hl := link_bounds hi hj b
  rcases mem_option.mp hx with rfl | rfl | ⟨rfl, hp⟩
  · omega
  · omega
  · obtain ⟨c, hc, _⟩ := occurs_iff.mp hp
    exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp hc).1 _

private theorem only_marker (hi : i < width w) (hj : j < height w) (hx : x < size w)
    (h : x ∈ optionSet w i j b) : x = cell w i j := by
  have hl := link_bounds hi hj b
  rw [mem_option, clause] at h
  omega

private theorem mem_extra {s : Finset ℕ} : s ∈ extra w ↔
    ∃ i < width w, ∃ j < height w, ∃ b, s ∈ pieces w i j b := by
  simp [extra, Bool.exists_bool]

private theorem extra_spec {s : Finset ℕ} (h : s ∈ extra w) :
    s.card ≠ 1 ∧ ∃ i < width w, ∃ j < height w, ∃ b, s ⊆ optionSet w i j b := by
  obtain ⟨i, hi, j, hj, b, hs⟩ := mem_extra.mp h
  have hm := cell_lt hi hj
  obtain ⟨hl, hu⟩ := link_bounds hi hj b
  have h₁ : cell w i j ≠ link w i j b := by omega
  have h₂ : cell w i j ≠ clause w j := by unfold clause; omega
  have h₃ : link w i j b ≠ clause w j := by unfold clause; omega
  suffices s.card ≠ 1 ∧ s ⊆ optionSet w i j b from ⟨this.1, i, hi, j, hj, b, this.2⟩
  unfold pieces faces at hs
  split at hs <;> rename_i hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [optionSet, hp, Finset.card_insert_of_notMem, h₁, h₂, h₃, Finset.insert_subset_iff]
  · rcases hs with rfl | rfl <;>
      simp [optionSet, hp, Finset.card_insert_of_notMem, h₁]

private theorem extra_bound (w : Word) : ∀ s ∈ extra w, s ⊆ Finset.range (targets w) := by
  intro s hs
  obtain ⟨i, hi, j, hj, b, h⟩ := (extra_spec hs).2
  exact h.trans (option_bound hi hj b)

private theorem all_faces (hi : i < width w) (hj : j < height w) (b : Bool)
    (s : Finset ℕ) (hs : s ⊆ optionSet w i j b) : s.card = 1 ∨ s ∈ extra w := by
  suffices s.card = 1 ∨ s ∈ pieces w i j b from
    this.imp_right fun h => mem_extra.mpr ⟨i, hi, j, hj, b, h⟩
  rw [← Finset.mem_powerset, optionSet] at hs
  unfold pieces faces
  have one (a : ℕ) : ({a} : Finset ℕ) = insert a ∅ := rfl
  split at hs <;> rename_i hp <;>
    simp only [one, Finset.powerset_insert, Finset.powerset_empty, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, exists_eq_left, or_and_right, exists_or] at hs <;>
    simp only [Finset.insert_empty] at hs <;>
    simp only [hp, ite_true, List.mem_cons, List.not_mem_nil] <;>
    grind [Finset.card_singleton]

private def Picks (w : Word) (z : ℕ → Bool) : Prop :=
  ∀ x < targets w, ∃ i < width w, ∃ j < height w,
    x ∈ optionSet w i j (z (cell w i j))

private theorem feasible_iff_picks (w : Word) :
    MinimumDisjunctiveNormalFormFeasible (instanceOf w) ↔ ∃ z, Picks w z := by
  constructor
  · intro h
    have sep (s : Finset ℕ) (hs : s ∈ extra w) (a : ℕ) (ha : a < size w) (hma : a ∈ s)
        (c : ℕ) (hc : c < size w) (hmc : c ∈ s) : a = c := by
      obtain ⟨i, hi, j, hj, _, hsub⟩ := (extra_spec hs).2
      exact (only_marker hi hj ha (hsub hma)).trans (only_marker hi hj hc (hsub hmc)).symm
    obtain ⟨B, hb, hc⟩ := cover_of_feasible (by unfold targets; omega) (extra_bound w)
      (fun _ hs => (extra_spec hs).1) sep h
    have extend (a : ℕ) : ∃ b : Bool, a < size w →
        B a ⊆ optionSet w (a % width w) (a / width w) b := by
      by_cases ha : a < size w
      · obtain ⟨ham, hs | hs⟩ := hb a ha
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
          rw [hx, Finset.mem_singleton] at ham
          refine ⟨false, fun _ => ?_⟩
          rw [hx, ← ham, Finset.singleton_subset_iff, mem_option]
          exact .inl (split_cell ha).2.2.symm
        · obtain ⟨i, hi, j, hj, b, hsub⟩ := (extra_spec hs).2
          have he := only_marker hi hj ha (hsub ham)
          refine ⟨b, fun _ => ?_⟩
          simpa only [he, (decode_cell hi j).1, (decode_cell hi j).2] using hsub
      · exact ⟨false, fun h => (ha h).elim⟩
    choose z hz using extend
    refine ⟨z, fun x hx => ?_⟩
    obtain ⟨a, ha, hma⟩ := hc x hx
    obtain ⟨hi, hj, he⟩ := split_cell ha
    exact ⟨_, hi, _, hj, by rw [he]; exact hz a ha hma⟩
  · rintro ⟨z, hz⟩
    refine feasible_of_cover (extra_bound w)
      (fun a => optionSet w (a % width w) (a / width w) (z a)) ?_ ?_ ?_
    · intro a ha
      exact option_bound (split_cell ha).1 (split_cell ha).2.1 _
    · intro a ha
      exact all_faces (split_cell ha).1 (split_cell ha).2.1 _
    · intro x hx
      obtain ⟨i, hi, j, hj, h⟩ := hz x hx
      refine ⟨_, cell_lt hi hj, ?_⟩
      simpa only [(decode_cell hi j).1, (decode_cell hi j).2] using h

-- A link is covered by false at that position or by true at the preceding one.
private theorem previous_true {z : ℕ → Bool} (hz : Picks w z) (hi : i < width w)
    (hj : j < height w) (hn : z (cell w i (nextPos w j)) = true) :
    z (cell w i j) = true := by
  have hm := cell_lt hi (next_lt hj)
  obtain ⟨u, hu, v, hv, hs⟩ := hz (size w + cell w i (nextPos w j)) (by unfold targets; omega)
  have h₀ := cell_lt hu hv
  rcases mem_option.mp hs with h | h | ⟨h, _⟩
  · omega
  · have e := cell_eq hi hu (Nat.add_left_cancel h)
    obtain ⟨rfl, he⟩ := e
    cases hb : z (cell w i v) with
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at he
      rw [he, hb] at hn
      contradiction
    | true =>
      simp only [hb, ite_true] at he
      have : j = v := by
        unfold nextPos at he
        unfold height at hj hv
        split_ifs at he <;> omega
      rwa [this]
  · unfold clause at h
    omega

private theorem consistent {z : ℕ → Bool} (hz : Picks w z) (hi : i < width w)
    (hj : j < height w) : z (cell w i j) = z (cell w i 0) := by
  have back (a t : ℕ) (hat : a ≤ t) (ht : t ≤ count w) (h : z (cell w i t) = true) :
      z (cell w i a) = true := by
    induction t, hat using Nat.le_induction with
    | base => exact h
    | succ t _ ih =>
      apply ih (by omega)
      apply previous_true hz hi (by unfold height; omega)
      simpa [nextPos, show t ≠ count w by omega] using h
  unfold height at hj
  rw [Bool.eq_iff_iff]
  refine ⟨back 0 j (by omega) (by omega), fun h => back j (count w) (by omega) le_rfl ?_⟩
  apply previous_true hz hi (by unfold height; omega)
  simpa [nextPos] using h

private theorem sat_of_picks {z : ℕ → Bool} (hz : Picks w z) : SAT w := by
  refine ⟨(List.range (width w)).map (fun i => z (cell w i 0)), ?_⟩
  intro c hc
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨i, hi, j, hj, hs⟩ := hz (clause w p) (Nat.add_lt_add_left hp _)
  have hm := cell_lt hi hj
  have hl := link_bounds hi hj (z (cell w i j))
  rcases mem_option.mp hs with h | h | ⟨h, hocc⟩
  · unfold clause at h; omega
  · unfold clause at h; omega
  · have he : p = j := Nat.add_left_cancel h
    subst j
    obtain ⟨c, hc, hc'⟩ := occurs_iff.mp hocc
    rw [List.getElem?_eq_getElem hp, Option.some.injEq] at hc
    subst c
    exact ⟨i, _, hc', by simp [List.getElem?_range hi, consistent hz hi hj]⟩

private theorem picks_of_sat (h : SAT w) : ∃ z, Picks w z := by
  obtain ⟨a, ha⟩ := h
  let z := fun x => a.getD (x % width w) false
  have hz (i : ℕ) (hi : i < width w) (j : ℕ) : z (cell w i j) = a.getD i false := by
    simp only [z, (decode_cell hi j).1]
  refine ⟨z, fun x hx => ?_⟩
  unfold targets at hx
  by_cases h₀ : x < size w
  · obtain ⟨hi, hj, he⟩ := split_cell h₀
    exact ⟨_, hi, _, hj, mem_option.mpr (.inl he.symm)⟩
  by_cases h₁ : x < size w + size w
  · obtain ⟨hi, hj, he⟩ := split_cell (w := w) (x := x - size w) (by omega)
    let i := (x - size w) % width w
    let j := (x - size w) / width w
    have hcell : x = size w + cell w i j := by rw [show cell w i j = _ from he]; omega
    cases hb : a.getD i false with
    | false =>
      refine ⟨i, hi, j, hj, mem_option.mpr (.inr (.inl ?_))⟩
      simpa only [link, hz i hi, hb, Bool.false_eq_true, ite_false] using hcell
    | true =>
      have prev : ∃ p < height w, nextPos w p = j := by
        have hj' : j < count w + 1 := hj
        by_cases hj₀ : j = 0
        · exact ⟨count w, by simp [height], by simp [nextPos, hj₀]⟩
        · exact ⟨j - 1, by unfold height; omega, by
            have hlt := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj₀) Nat.one_pos)
              (Nat.le_of_lt_succ hj')
            simp [nextPos, hlt.ne, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀)]⟩
      obtain ⟨p, hp, he'⟩ := prev
      refine ⟨i, hi, p, hp, mem_option.mpr (.inr (.inl ?_))⟩
      simpa only [link, hz i hi, hb, ite_true, he'] using hcell
  · let j := x - (size w + size w)
    have hj : j < count w := by unfold j; omega
    have hj' : j < (decodeCNF w).length := hj
    have hc := List.getElem_mem hj'
    obtain ⟨i, b, hi, hb⟩ := ha _ hc
    have hl := length_le_of_mem_decodeAux w [] _ hc
    have hi' : i < width w := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      unfold width
      simp only [List.length_nil] at hl
      omega
    refine ⟨i, hi', j, Nat.lt_succ_of_lt hj, mem_option.mpr (.inr (.inr ⟨?_, ?_⟩))⟩
    · unfold clause j; omega
    · rw [hz i hi', List.getD_eq_getElem?_getD, hb]
      exact occurs_iff.mpr ⟨_, List.getElem?_eq_getElem hj', hi⟩

private theorem correct (w : Word) : denseSatDec w =
    minimumDisjunctiveNormalFormDec (BitstringEncoding.bitEncode (instanceOf w)) := by
  have hw : WellFormed (instanceOf w) := wellFormed_table (Nat.add_pos_left
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _)
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, minimumDisjunctiveNormalFormDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and, feasible_iff_picks]
  exact ⟨picks_of_sat, fun ⟨_, h⟩ => sat_of_picks h⟩

/-! ### Reading a dense formula

A scan consumes pairs of bits. Writing nothing for a slot gives one false bit per
completed clause. Writing one framed bit of the polarity mask per slot gives the
self-delimiting mask of each completed clause, possibly followed by a partial mask.
We never index into that suffix.
-/

open BitstringEncoding ComplexityTheory PolynomialEncoding StreamScan FrameLoop
open KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private def readPair (out : Option Bool → Word) : Option Bool → Bool → Option Bool × Word
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, out none)
  | some true, s => (none, out (some (!s)))

private def stream (out : Option Bool → Word) := scan (readPair out) (fun _ => []) none

private theorem stream_count (w : Word) (cur : Clause) :
    stream (fun _ => []) w = List.replicate (decodeAux w cur).length false := by
  unfold stream
  induction w, cur using decodeAux.induct with
  | case1 r cur ih | case2 r cur ih | case3 _ r cur ih =>
    simp [decodeAux, scan, readPair, ih, List.replicate_succ]
  | case4 r cur h₁ h₂ h₃ =>
    rw [decodeAux.eq_4 r cur h₁ h₂ h₃]
    rcases r with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> simp_all [scan, readPair]

private def mask (b : Bool) (c : Clause) := c.map fun s => s == some b
private def slot (b : Bool) (s : Option Bool) := [true, s == some b]

private theorem stream_mask (b : Bool) (w : Word) (cur : Clause) :
    ∃ tail, cur.reverse.flatMap (slot b) ++ stream (slot b) w =
      (decodeAux w cur).flatMap (fun c => delimit (mask b c)) ++ tail := by
  induction w, cur using decodeAux.induct with
  | case1 r cur ih =>
    obtain ⟨tail, ht⟩ := ih
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append] at ht
    have e : stream (slot b) (false :: false :: r) = false :: stream (slot b) r := rfl
    refine ⟨tail, ?_⟩
    rw [e, ht, decodeAux, List.flatMap_cons, DenseSAT.Converter.delimit_eq, mask,
      List.flatMap_map]
    simp only [List.append_assoc, List.cons_append]
    rfl
  | case2 r cur ih | case3 _ r cur ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail, ?_⟩
    simpa only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, decodeAux, stream, scan, readPair, List.nil_append] using ht
  | case4 r cur h₁ h₂ h₃ =>
    rw [decodeAux.eq_4 r cur h₁ h₂ h₃, List.flatMap_nil]
    exact ⟨_, rfl⟩

private theorem read_mask (b : Bool) (cs : CNF) (tail : Word) (j : ℕ) (hj : j < cs.length) :
    firstFrame (afterFrame^[j] (cs.flatMap (fun c => delimit (mask b c)) ++ tail)) =
      mask b cs[j] := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases j with
    | zero => simp
    | succ j => rw [Function.iterate_succ_apply, afterFrame_delimit]; exact ih j (by simpa using hj)

public theorem polyCount {f : Word → Word} (hf : IsPolyTime f) : PolyCount (count ∘ f) := by
  have h : IsPolyTime (stream (fun _ => [])) := polyScan _ _ _
  rw [show stream (fun _ => []) = fun w => List.replicate (count w) false from
    funext fun w => stream_count w []] at h
  exact hf.comp h

public theorem polyOccurs {f : Word → Word} {u v : Word → ℕ} (hf : IsPolyTime f)
    (hu : PolyCount u) (hv : PolyCount v) (b : Bool) :
    IsPolyTime fun x => occurs (f x) (u x) (v x) b := by
  have hstream : IsPolyTime (stream (slot b)) := polyScan _ _ _
  have hsel := polyCountIterate polyAfterFrame length_afterFrame_le hv (hf.comp hstream)
  have hread := polyHead (polyCountIterate polyTail (by simp) hu (hsel.comp polyFirstFrame))
  have hvalid := (hv.add (PolyCount.const 1)).le (polyCount hf)
  convert IsPolyTime.combine Bool.and hvalid hread using 2 with x
  simp only [Function.comp_apply, List.tail_iterate, count, List.headD_eq_head?_getD,
    List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
  by_cases h : v x < (decodeCNF (f x)).length
  · obtain ⟨tail, ht⟩ := stream_mask b (f x) []
    change [] ++ _ = (decodeCNF (f x)).flatMap _ ++ tail at ht
    rw [List.nil_append] at ht
    rw [ht, read_mask b _ _ _ h, occurs, List.getElem?_eq_getElem h, mask, List.getElem?_map]
    cases hslot : (decodeCNF (f x))[v x][u x]? <;>
      simp [hslot, show v x + 1 ≤ (decodeCNF (f x)).length from h]
  · simp [occurs, h, show ¬v x + 1 ≤ (decodeCNF (f x)).length from h]

/-! ### Enumerating the small supports and encoding the instance -/

private theorem polyFaces {a l c r : Word → ℕ} {p : Word → Bool} (ha : PolyCount a)
    (hl : PolyCount l) (hc : PolyCount c) (hr : PolyCount r) (hp : IsPolyTime p) :
    IsPolyTime fun w => (faces (a w) (l w) (c w) (p w)).flatMap fun s => delimit (row (r w) s) := by
  have enc {s : Word → Finset ℕ} (hs : PolySupport s) :=
    (PolySupport.write hr hs).comp polyDelimit
  have h₀ := enc PolySupport.empty
  have h₁ := enc (PolySupport.insert ha (PolySupport.insert hl PolySupport.empty))
  have h₂ := enc (PolySupport.insert ha (PolySupport.insert hc PolySupport.empty))
  have h₃ := enc (PolySupport.insert hl (PolySupport.insert hc PolySupport.empty))
  have h₄ := enc (PolySupport.insert ha (PolySupport.insert hl (PolySupport.insert hc
    PolySupport.empty)))
  have he := polyIte hp (polyAppend h₀ (polyAppend h₁ (polyAppend h₂ (polyAppend h₃ h₄))))
    (polyAppend h₀ h₁)
  convert he using 2 with w
  cases p w <;> simp [faces]

private theorem polyWidth {f : Word → Word} (hf : IsPolyTime f) : PolyCount (width ∘ f) :=
  (PolyCount.length hf).add (PolyCount.const 1)

private theorem polyHeight {f : Word → Word} (hf : IsPolyTime f) : PolyCount (height ∘ f) :=
  (polyCount hf).add (PolyCount.const 1)

private theorem polySize {f : Word → Word} (hf : IsPolyTime f) : PolyCount (size ∘ f) :=
  (polyHeight hf).mul (polyWidth hf)

private theorem polyTargets {f : Word → Word} (hf : IsPolyTime f) : PolyCount (targets ∘ f) :=
  ((polySize hf).add (polySize hf)).add (polyCount hf)

private theorem polyPieces {f : Word → Word} {u v : Word → ℕ} (hf : IsPolyTime f)
    (hu : PolyCount u) (hv : PolyCount v) (b : Bool) :
    IsPolyTime fun x => (pieces (f x) (u x) (v x) b).flatMap fun s =>
      delimit (row (targets (f x)) s) := by
  have hm := hu.add ((polyWidth hf).mul hv)
  have hnext : PolyCount (fun x => nextPos (f x) (v x)) := by
    have h := hv.eq (polyCount hf)
    have hsucc := hv.add (PolyCount.const 1)
    unfold PolyCount at hsucc ⊢
    convert polyIte h (polyConst []) hsucc using 2 with x
    simp only [Function.comp_apply, nextPos, decide_eq_true_eq]
    split <;> rfl
  have hlink : PolyCount (fun x => link (f x) (u x) (v x) b) := by
    cases b
    · exact (polySize hf).add hm
    · exact (polySize hf).add (hu.add ((polyWidth hf).mul hnext))
  exact polyFaces hm hlink (((polySize hf).add (polySize hf)).add hv) (polyTargets hf)
    (polyOccurs hf hu hv b)

private theorem polyExtra : IsPolyTime fun w => (extra w).flatMap fun s =>
    delimit (row (targets w) s) := by
  have hid : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  let block := fun w i j => (pieces w i j false ++ pieces w i j true).flatMap fun s =>
    delimit (row (targets w) s)
  simp only [extra, List.flatMap_assoc]
  apply polyFlatMapRange (f := fun w i => (List.range (height w)).flatMap (block w i))
    (polyWidth hid)
  apply polyFlatMapRange (f := fun s => block (afterFrame s) (firstFrame s).length)
    (polyHeight polyAfterFrame)
  have hf := polyAfterFrame.comp polyAfterFrame
  have hu := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hv := PolyCount.length polyFirstFrame
  simp only [block, List.flatMap_append]
  exact polyAppend (polyPieces hf hu hv false) (polyPieces hf hu hv true)

private theorem polyInstance : IsPolyTime (fun w => bitEncode (instanceOf w)) := by
  have hid : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  exact poly_table (r := targets) (k := size) (d := extra) (polyTargets hid) (polySize hid)
    extra_bound polyExtra

end Grid

/-- **SAT reduces to MINIMUM DISJUNCTIVE NORMAL FORM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [LO9]; Gimpel (1965); Allender,
Hellerstein, McCabe, Pitassi, and Saks (2008). -/
public theorem satDec_polyManyOneRed_minimumDisjunctiveNormalForm :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumDisjunctiveNormalFormDec := by
  exact (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, Grid.polyInstance, Grid.correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm
