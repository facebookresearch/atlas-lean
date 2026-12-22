/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxNTimesCoverageDefs

import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Card

/-!
# SAT reduces to MAXIMUM n-TIMES COVERAGE

`satDec_polyManyOneRed_maxNTimesCoverage` composes the reduction from SAT to 3-COLOR with a
reduction from 3-COLOR to MAXIMUM n-TIMES COVERAGE with `n = 1`, unit weights and unit
multiplicities. A graph on `m` vertices gives one overlay `(w, d)` for each vertex `w` and color
`d`, one element for each vertex and one element `(u, v, c)` for each pair of vertices and color.
The overlay `(w, d)` covers the vertex element `w`, and covers `(u, v, c)` unless `uv` is an edge
with `u < v` and `w` is not an endpoint of `uv` or `d = c`. With budget `m`, covering every
vertex element forces one overlay per vertex, that is a coloring, and the element `(u, v, c)` is
then covered exactly when `u` and `v` do not both get the color `c`.

The output is written directly by nested loops over unary counters, with entries computed by
comparisons of unary frames, so no Turing machine is built by hand.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage

section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

-- Reframe the unary graph as a count followed by a list of pairs of unary words.
private def readBit : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def readGraph := scan readBit (fun _ => [])

private def rawPair (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def rawEdges (es : List (ℕ × ℕ)) : Bits := ((es.map rawPair).map delimit).flatten

private theorem readSecond (v : ℕ) (r : Bits) :
    readGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ readGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem readPair (u v : ℕ) (r : Bits) :
    readGraph (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (rawPair (u, v)) ++ readGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (readSecond v r)
  | succ u ih =>
    unfold readGraph rawPair unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph none (encodeE n es) = delimit (unary n) ++ rawEdges es := by
  induction n with
  | zero =>
    suffices h : readGraph (some false) (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        rawEdges es from congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [readPair, ih]
      rfl
  | succ n ih =>
    unfold encodeE readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private def equalSize (x y : Bits) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length)

private theorem polyEqualSize {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => equalSize (a s) (b s)) :=
  IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)

private def sameEdge (c b : Bits) : Bool :=
  (equalSize (firstFrame c) (firstFrame b) && equalSize (afterFrame c) (afterFrame b)) ||
  (equalSize (firstFrame c) (afterFrame b) && equalSize (afterFrame c) (firstFrame b))

private theorem polySameEdge :
    IsPolyTime (fun s => sameEdge (firstFrame s) (afterFrame s)) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyEqualSize hu ha) (polyEqualSize hv hb))
    (IsPolyTime.combine Bool.and (polyEqualSize hu hb) (polyEqualSize hv ha))

private theorem hasEdge (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameEdge (rawPair (u, v)) (rawEdges es) = true ↔
      (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨b, ⟨⟨i, j⟩, he, rfl⟩, h⟩
    simp only [sameEdge, rawPair, firstFrame_delimit, afterFrame_delimit, equalSize, unary,
      List.length_replicate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · left
      rwa [show u = i by omega, show v = j by omega]
    · right
      rwa [show v = i by omega, show u = j by omega]
  · rintro (h | h)
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, equalSize]⟩
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, rawPair, equalSize]⟩

private theorem colorable_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    (edgeGraph n es).Colorable 3 ↔ ∃ χ : Fin n → Fin 3, ∀ v w : Fin n, v < w →
      decide ((v.val, w.val) ∈ es ∨ (w.val, v.val) ∈ es) = true → χ v ≠ χ w := by
  constructor
  · rintro ⟨C⟩
    refine ⟨C, fun v w hvw ha => C.valid ?_⟩
    simp only [decide_eq_true_eq] at ha
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw.ne, ha⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨SimpleGraph.Coloring.mk χ fun {v w} hadj => ?_⟩
    obtain ⟨hne, ha⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    rcases lt_or_gt_of_ne hne with h | h
    · exact hχ v w h (by simpa using ha)
    · exact (hχ w v h (by simpa [or_comm] using ha)).symm

/-! ### The coverage instance of a graph -/

private abbrev Col := ℕ ⊕ (ℕ × ℕ × ℕ)

private def ovs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun w => (List.range 3).map fun d => (w, d)

private def cols (n : ℕ) : List Col :=
  (List.range n).map Sum.inl ++ (List.range n).flatMap fun u => (List.range n).flatMap fun v =>
    (List.range 3).map fun c => Sum.inr (u, v, c)

private def hit (A : ℕ → ℕ → Bool) (o : ℕ × ℕ) : Col → Bool
  | .inl v => decide (v = o.1)
  | .inr (u, v, c) =>
    !(decide (u < v) && A u v) || ((decide (o.1 = u) || decide (o.1 = v)) && !decide (o.2 = c))

private def inst (n : ℕ) (A : ℕ → ℕ → Bool) : Instance :=
  (1, (ovs n).map (fun o => (cols n).map fun c => if hit A o c then 1 else 0),
    (cols n).map (fun _ => 1), n, (cols n).length)

private theorem unit_fold (m : ℕ) (es : List ℕ) (h : ∀ e ∈ es, e < m) :
    es.foldr (fun e acc => (List.replicate m 1).getD e 0 + acc) 0 = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldr_cons, List.getD_replicate 1 (h e (by simp)),
      ih (fun j hj => h j (by simp [hj])), List.length_cons]
    omega

private theorem unit_coverage (sub : List (List ℕ)) (m : ℕ) :
    m ≤ coveredWeight 1 sub (List.replicate m 1) ↔
      ∀ e < m, 0 < (sub.map fun r => r.getD e 0).sum := by
  let es := (List.range m).filter fun e => 1 ≤ (sub.map fun r => r.getD e 0).sum
  have he : ∀ e ∈ es, e < m := by
    intro e h
    exact List.mem_range.mp (List.mem_filter.mp h).1
  have hw : coveredWeight 1 sub (List.replicate m 1) = es.length := by
    simpa only [coveredWeight, List.length_replicate] using unit_fold m es he
  rw [hw]
  have hle : es.length ≤ m := by
    simpa [es] using List.length_filter_le
      (fun e => decide (1 ≤ (sub.map fun r => r.getD e 0).sum)) (List.range m)
  rw [hle.ge_iff_eq]
  simpa only [es, List.length_range, List.mem_range, decide_eq_true_eq, Nat.succ_le_iff] using
    (List.length_filter_eq_length_iff (l := List.range m)
      (p := fun e => decide (1 ≤ (sub.map fun r => r.getD e 0).sum)))

private theorem row_get {β : Type} (cs : List β) (h : β → Bool) (e : ℕ) (he : e < cs.length) :
    (cs.map fun c => if h c then 1 else 0).getD e 0 = if h cs[e] then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using he)]
  simp

private theorem rows_cover {β : Type} (cs : List β) (h : ℕ × ℕ → β → Bool)
    (ls : List (ℕ × ℕ)) :
    cs.length ≤ coveredWeight 1 (ls.map fun o => cs.map fun c => if h o c then 1 else 0)
      (List.replicate cs.length 1) ↔ ∀ c ∈ cs, ∃ l ∈ ls, h l c = true := by
  rw [unit_coverage]
  have hpos (e : ℕ) (he : e < cs.length) :
      0 < ((ls.map fun o => cs.map fun c => if h o c then 1 else 0).map
        fun r => r.getD e 0).sum ↔ ∃ l ∈ ls, h l cs[e] = true := by
    rw [List.sum_pos_iff_exists_pos_nat]
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    constructor
    · rintro ⟨a, ⟨l, hl, rfl⟩, ha⟩
      rw [row_get cs (h l) e he] at ha
      exact ⟨l, hl, by split at ha <;> simp_all⟩
    · rintro ⟨l, hl, hh⟩
      exact ⟨_, ⟨l, hl, rfl⟩, by rw [row_get cs (h l) e he]; simp [hh]⟩
  constructor
  · intro hc c hmem
    obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact (hpos e he).mp (hc e he)
  · intro hc e he
    exact (hpos e he).mpr (hc cs[e] (List.getElem_mem he))

private theorem inst_wellFormed (n : ℕ) (A : ℕ → ℕ → Bool) : WellFormed (inst n A) := by
  intro r hr
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hr
  simp [inst]

private theorem inst_feasible (n : ℕ) (A : ℕ → ℕ → Bool) :
    Feasible (inst n A) ↔ ∃ ls : List (ℕ × ℕ), ls.Sublist (ovs n) ∧ ls.length ≤ n ∧
      ∀ c ∈ cols n, ∃ l ∈ ls, hit A l c = true := by
  unfold Feasible inst
  simp only [List.map_const']
  constructor
  · rintro ⟨sub, hs, hk, hw⟩
    obtain ⟨ls, hl, rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨ls, hl, by simpa using hk, (rows_cover _ _ _).mp hw⟩
  · rintro ⟨ls, hs, hk, hw⟩
    exact ⟨_, hs.map _, by simpa using hk, (rows_cover _ _ _).mpr hw⟩

private theorem mem_ovs (n w d : ℕ) : (w, d) ∈ ovs n ↔ w < n ∧ d < 3 := by
  simp [ovs]

private theorem map_sublist_flatMap {α β : Type} (L : List α) (f : α → β) (g : α → List β)
    (h : ∀ a ∈ L, f a ∈ g a) : (L.map f).Sublist (L.flatMap g) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.flatMap_cons]
    exact (List.singleton_sublist.mpr (h a (by simp))).append
      (ih fun b hb => h b (by simp [hb]))

private theorem core (n : ℕ) (A : ℕ → ℕ → Bool) :
    (∃ ls : List (ℕ × ℕ), ls.Sublist (ovs n) ∧ ls.length ≤ n ∧
      ∀ c ∈ cols n, ∃ l ∈ ls, hit A l c = true) ↔
      ∃ χ : Fin n → Fin 3, ∀ v w : Fin n, v < w → A v w = true → χ v ≠ χ w := by
  constructor
  · rintro ⟨ls, hs, hk, hc⟩
    have hmem : ∀ l ∈ ls, l.1 < n ∧ l.2 < 3 := fun l hl => (mem_ovs n l.1 l.2).mp (hs.subset hl)
    have hv : ∀ v < n, ∃ d, (v, d) ∈ ls := by
      intro v hv
      obtain ⟨⟨w, d⟩, hl, hh⟩ := hc (.inl v) (by simp [cols, hv])
      simp only [hit, decide_eq_true_eq] at hh
      subst hh
      exact ⟨d, hl⟩
    have hsub : (List.range n).toFinset ⊆ (ls.map Prod.fst).toFinset := by
      intro v hv'
      rw [List.mem_toFinset, List.mem_range] at hv'
      obtain ⟨d, hd⟩ := hv v hv'
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hd, rfl⟩)
    have hcard : (ls.map Prod.fst).toFinset.card = (ls.map Prod.fst).length := by
      have h₁ := Finset.card_le_card hsub
      have h₂ := (ls.map Prod.fst).toFinset_card_le
      have h₃ : (List.range n).toFinset.card = n := by
        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      simp only [List.length_map] at h₂ ⊢
      omega
    have hn : (ls.map Prod.fst).Nodup :=
      (Multiset.toFinset_card_eq_card_iff_nodup (m := (ls.map Prod.fst : Multiset ℕ))).mp
        hcard
    have uniq : ∀ a b b', (a, b) ∈ ls → (a, b') ∈ ls → b = b' := by
      intro a b b' h₁ h₂
      have he := List.inj_on_of_nodup_map hn h₁ h₂ rfl
      cases he
      rfl
    let χ : Fin n → Fin 3 := fun v =>
      ⟨Classical.choose (hv v v.2), (hmem _ (Classical.choose_spec (hv v v.2))).2⟩
    have hχ : ∀ v : Fin n, (v.val, (χ v).val) ∈ ls := fun v => Classical.choose_spec (hv v v.2)
    refine ⟨χ, fun v w hvw ha heq => ?_⟩
    obtain ⟨⟨x, d⟩, hl, hh⟩ := hc (.inr (v.val, w.val, (χ v).val)) (by
      simp only [cols, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨v, v.2, w, w.2, (χ v).val, (χ v).2, rfl⟩)
    simp only [hit, Fin.lt_def.mp hvw, ha, decide_true, Bool.and_true, Bool.not_true,
      Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hh
    rcases hh with ⟨rfl | rfl, hd⟩
    · exact hd (uniq _ _ _ hl (hχ v))
    · rw [heq] at hd
      exact hd (uniq _ _ _ hl (hχ w))
  · rintro ⟨χ, hχ⟩
    let f : ℕ → ℕ := fun v => if h : v < n then (χ ⟨v, h⟩).val else 0
    have hf : ∀ v (h : v < n), f v = (χ ⟨v, h⟩).val := fun v h => by simp [f, h]
    have hin : ∀ v < n, (v, f v) ∈ (List.range n).map fun v => (v, f v) :=
      fun v hv => List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩
    refine ⟨(List.range n).map fun v => (v, f v), ?_, by simp, ?_⟩
    · refine map_sublist_flatMap _ _ _ fun v hv => ?_
      rw [List.mem_range] at hv
      exact List.mem_map.mpr ⟨f v, List.mem_range.mpr (by rw [hf v hv]; exact (χ _).2), rfl⟩
    · intro c hc
      simp only [cols, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hc
      rcases hc with ⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, c, -, rfl⟩
      · exact ⟨(v, f v), hin v hv, by simp [hit]⟩
      · by_cases ha : u < v ∧ A u v = true
        · have hne := hχ ⟨u, hu⟩ ⟨v, hv⟩ (Fin.lt_def.mpr ha.1) ha.2
          by_cases hcu : f u = c
          · refine ⟨(v, f v), hin v hv, ?_⟩
            have hcv : f v ≠ c := by
              intro h
              apply hne
              ext
              rw [← hf u hu, ← hf v hv, hcu, h]
            simp [hit, hcv]
          · exact ⟨(u, f u), hin u hu, by simp [hit, hcu]⟩
        · refine ⟨(u, f u), hin u hu, ?_⟩
          have : (decide (u < v) && A u v) = false := by
            cases h : A u v <;> simp_all
          simp [hit, this]

private theorem dec_inst (n : ℕ) (A : ℕ → ℕ → Bool) :
    maxNTimesCoverageDec (bitEncode (inst n A)) =
      decide (∃ χ : Fin n → Fin 3, ∀ v w : Fin n, v < w → A v w = true → χ v ≠ χ w) := by
  rw [Bool.eq_iff_iff]
  simp only [maxNTimesCoverageDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [← core, ← inst_feasible]
  exact ⟨fun h => h.2, fun h => ⟨inst_wellFormed n A, h⟩⟩

/-! ### Writing the instance in polynomial time -/

private def fr : ℕ → Bits → Bits
  | 0, x => firstFrame x
  | k + 1, x => fr k (afterFrame x)

private def skipF : ℕ → Bits → Bits
  | 0, x => x
  | k + 1, x => skipF k (afterFrame x)

private theorem polyFr : ∀ k, IsPolyTime (fr k)
  | 0 => polyFirstFrame
  | k + 1 => polyAfterFrame.comp (polyFr k)

private theorem polySkipF : ∀ k, IsPolyTime (skipF k)
  | 0 => polyId
  | k + 1 => polyAfterFrame.comp (polySkipF k)

@[simp] private theorem fr_zero (a x : Bits) : fr 0 (delimit a ++ x) = a := firstFrame_delimit _ _

@[simp] private theorem fr_succ (k : ℕ) (a x : Bits) : fr (k + 1) (delimit a ++ x) = fr k x := by
  simp only [fr, afterFrame_delimit]

@[simp] private theorem skipF_succ (k : ℕ) (a x : Bits) :
    skipF (k + 1) (delimit a ++ x) = skipF k x := by
  simp only [skipF, afterFrame_delimit]

@[simp] private theorem skipF_zero (x : Bits) : skipF 0 x = x := rfl

private def loop (cnt f : Bits → Bits) (x : Bits) : Bits := collect f (cnt x).length x

private theorem polyLoop {cnt f : Bits → Bits} (hc : IsPolyTime cnt) (hf : IsPolyTime f) :
    IsPolyTime (loop cnt f) := by
  have := (polyPack hc polyId).comp (polyCollect hf)
  convert this using 1
  funext x
  simp [loop, firstFrame_delimit, afterFrame_delimit]

private theorem loop_range (cnt f : Bits → Bits) (x : Bits) :
    loop cnt f x = (List.range (cnt x).length).flatMap fun i => f (delimit (unary i) ++ x) := rfl

private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

-- A loop over the columns: the vertices, then the triples `(u, v, c)`; `fr k` holds `n`.
private def colLoop (k : ℕ) (gV gE : Bits → Bits) (s : Bits) : Bits :=
  loop (fr k) gV s ++ loop (fr k) (loop (fr (k + 1)) (loop (fun _ => unary 3) gE)) s

private theorem polyColLoop (k : ℕ) {gV gE : Bits → Bits} (hV : IsPolyTime gV)
    (hE : IsPolyTime gE) : IsPolyTime (colLoop k gV gE) :=
  polyAppend (polyLoop (polyFr k) hV)
    (polyLoop (polyFr k) (polyLoop (polyFr (k + 1)) (polyLoop (polyConst _) hE)))

private theorem colLoop_eq {n : ℕ} (k : ℕ) (gV gE : Bits → Bits) (e : Col → Bits) (s : Bits)
    (hx : fr k s = unary n) (hV : ∀ v, gV (delimit (unary v) ++ s) = e (.inl v))
    (hE : ∀ u v c,
      gE (delimit (unary c) ++ (delimit (unary v) ++ (delimit (unary u) ++ s))) =
        e (.inr (u, v, c))) :
    colLoop k gV gE s = (cols n).flatMap e := by
  simp only [colLoop, loop_range, hx, length_unary, fr_succ, hV, hE, cols, List.flatMap_append,
    List.flatMap_map, List.flatMap_assoc]

/-! #### Entries -/

private def entN (b : Bool) : Bits := delimit (bitEncode (if b then 1 else 0 : ℕ))

private def eqF (j k : ℕ) (r : Bits) : Bool := equalSize (fr j r) (fr k r)

private def ltF (j k : ℕ) (r : Bits) : Bool :=
  decide ((unary 1 ++ fr j r).length ≤ (fr k r).length)

private def adjF (j k e : ℕ) (r : Bits) : Bool :=
  anyF sameEdge (delimit (fr j r) ++ fr k r) (skipF e r)

-- Frames of an edge entry: `c, v, u, d, w, n`, then the edges.
private def pE (r : Bits) : Bool :=
  !(ltF 2 1 r && adjF 2 1 6 r) || ((eqF 4 2 r || eqF 4 1 r) && !eqF 3 0 r)

private theorem polyEqF (j k : ℕ) : IsPolyTime (eqF j k) := polyEqualSize (polyFr j) (polyFr k)

private theorem polyLtF (j k : ℕ) : IsPolyTime (ltF j k) :=
  (polyPair (polyFr k) (polyAppend (polyConst (unary 1)) (polyFr j))).comp polyLengthLe

private theorem polyAdjF (j k e : ℕ) : IsPolyTime (adjF j k e) :=
  polyAnyF polySameEdge (polyPack (polyFr j) (polyFr k)) (polySkipF e)

private theorem polyPE : IsPolyTime pE := by
  unfold pE
  exact IsPolyTime.combine Bool.or
    (polyNotB (IsPolyTime.combine Bool.and (polyLtF 2 1) (polyAdjF 2 1 6)))
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.or (polyEqF 4 2) (polyEqF 4 1))
      (polyNotB (polyEqF 3 0)))

private theorem polyEntN {g : Bits → Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun r => entN (g r)) := by
  have := polyIte hg (polyConst (entN true)) (polyConst (entN false))
  convert this using 1
  funext r
  cases g r <;> rfl

private abbrev ctx (n : ℕ) (es : List (ℕ × ℕ)) : Bits := delimit (unary n) ++ rawEdges es

private def adjE (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

private theorem eqS (a b : ℕ) : equalSize (unary a) (unary b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp only [equalSize, length_unary, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem ltS (a b : ℕ) :
    decide ((unary 1 ++ unary a).length ≤ (unary b).length) = decide (a < b) := by
  simp only [List.length_append, length_unary, decide_eq_decide]
  omega

private theorem adjS (es : List (ℕ × ℕ)) (u v : ℕ) :
    anyF sameEdge (delimit (unary u) ++ unary v) (rawEdges es) = adjE es u v := by
  rw [adjE, Bool.eq_iff_iff, decide_eq_true_eq]
  exact hasEdge u v es

private theorem pV_eq (n : ℕ) (es : List (ℕ × ℕ)) (w d v : ℕ) :
    eqF 0 2 (delimit (unary v) ++ (delimit (unary d) ++ (delimit (unary w) ++ ctx n es))) =
      hit (adjE es) (w, d) (.inl v) := by
  simp only [eqF, fr_zero, fr_succ, eqS, hit]

private theorem pE_eq (n : ℕ) (es : List (ℕ × ℕ)) (w d u v c : ℕ) :
    pE (delimit (unary c) ++ (delimit (unary v) ++ (delimit (unary u) ++
      (delimit (unary d) ++ (delimit (unary w) ++ ctx n es))))) =
      hit (adjE es) (w, d) (.inr (u, v, c)) := by
  simp only [pE, ltF, adjF, eqF, ctx, fr_zero, fr_succ, skipF_succ, skipF_zero, eqS, ltS, adjS,
    hit]

/-! #### The rows, the weights and the output -/

private def rowF (s : Bits) : Bits :=
  delimit (colLoop 2 (fun r => entN (eqF 0 2 r)) (fun r => entN (pE r)) s)

private def rowsAll (x : Bits) : Bits := loop (fr 0) (loop (fun _ => unary 3) rowF) x

private def wbit : Bits := delimit (bitEncode (1 : ℕ))

private def weights (x : Bits) : Bits := colLoop 0 (fun _ => wbit) (fun _ => wbit) x

private def colsU (x : Bits) : Bits := colLoop 0 (fun _ => unary 1) (fun _ => unary 1) x

private def out (x : Bits) : Bits :=
  wbit ++ (delimit (rowsAll x) ++ (delimit (weights x) ++
    (delimit (bitEncode (fr 0 x).length) ++ bitEncode (colsU x).length)))

private theorem polyOut : IsPolyTime out := by
  have hr : IsPolyTime rowF :=
    (polyColLoop 2 (polyEntN (polyEqF 0 2)) (polyEntN polyPE)).comp polyDelimit
  have hrs : IsPolyTime rowsAll := polyLoop (polyFr 0) (polyLoop (polyConst _) hr)
  have hw : IsPolyTime weights := polyColLoop 0 (polyConst _) (polyConst _)
  have hc : IsPolyTime colsU := polyColLoop 0 (polyConst _) (polyConst _)
  exact polyAppend (polyConst _) (polyPack hrs (polyPack hw
    (polyPack ((polyFr 0).comp polyNumber) (hc.comp polyNumber))))

private theorem rowF_eq (n : ℕ) (es : List (ℕ × ℕ)) (w d : ℕ) :
    rowF (delimit (unary d) ++ (delimit (unary w) ++ ctx n es)) =
      delimit ((cols n).flatMap fun c => entN (hit (adjE es) (w, d) c)) := by
  rw [rowF, colLoop_eq (n := n) 2 _ _ (fun c => entN (hit (adjE es) (w, d) c)) _ (by simp)
    (fun v => by rw [pV_eq]) (fun u v c => by rw [pE_eq])]

private theorem rowsAll_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    rowsAll (ctx n es) = (ovs n).flatMap fun o =>
      delimit ((cols n).flatMap fun c => entN (hit (adjE es) o c)) := by
  simp only [rowsAll, loop_range, fr_zero, length_unary, rowF_eq, ovs, List.flatMap_assoc,
    List.flatMap_map]

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (L : List α) :
    bitEncode L = L.flatMap fun a => delimit (bitEncode a) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, ← ih]
    rfl

private theorem length_flatMap_one {α : Type} (l : List α) :
    (l.flatMap fun _ => unary 1).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_unary, List.length_cons]
    omega

private theorem out_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    out (ctx n es) = bitEncode (inst n (adjE es)) := by
  have hx : fr 0 (ctx n es) = unary n := fr_zero _ _
  have e : bitEncode (inst n (adjE es)) = delimit (bitEncode (1 : ℕ)) ++
      (delimit (bitEncode ((ovs n).map fun o =>
        (cols n).map fun c => if hit (adjE es) o c then 1 else 0)) ++
      (delimit (bitEncode ((cols n).map fun _ => (1 : ℕ))) ++
      (delimit (bitEncode n) ++ bitEncode (cols n).length))) := rfl
  rw [e, out, weights, colsU, colLoop_eq 0 _ _ (fun _ => wbit) _ hx (fun _ => rfl)
    (fun _ _ _ => rfl), colLoop_eq 0 _ _ (fun _ => unary 1) _ hx (fun _ => rfl)
    (fun _ _ _ => rfl), length_flatMap_one, hx, length_unary, rowsAll_eq]
  simp only [bitEncode_list, List.flatMap_map, entN, wbit]

end Helpers

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **SAT reduces to MAXIMUM n-TIMES COVERAGE.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Liu, Dimitrakakis, Carter and Gifford (2022). -/
public theorem satDec_polyManyOneRed_maxNTimesCoverage :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxNTimesCoverageDec
    := by
  refine ⟨out ∘ readGraph none ∘ reduceCol,
    isPolyTime_reduceCol.comp ((polyScan readBit (fun _ => []) none).comp polyOut), ?_⟩
  intro x
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, read_encodeE]
  change col3Dec (encodeE n es) = maxNTimesCoverageDec (out (ctx n es))
  rw [out_eq, dec_inst, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, decide_eq_true_eq]
  exact ⟨fun h => (colorable_iff n es).1 h.2,
    fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, (colorable_iff n es).2 h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage
