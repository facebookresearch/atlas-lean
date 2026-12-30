/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Forall2

/-!
# SAT reduces to membership for a fixed ε-free TOL grammar

Use the loop-free graphs produced by `Cslib.Complexity.Karp.reduceCol`. Drop the vertex count,
write each endpoint `i` as `i` zeros followed by a one, and finish the word with a two.

The start symbol `3` can emit pairs of counters of different colours. Once per vertex, choose
one colour table globally. Each counter writes a zero and continues, or, only if it matches the
table colour, writes a one and stops. Thus the number of zeros identifies a vertex and the
corresponding table gives its colour, shared across all occurrences. Although *every* sentential
form belongs to the TOL language, the reduction only asks about words over `0, 1, 2`.

For the grammar constructed here `fixedGrammar_mem_NP` supplies the other half of
NP-completeness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open BitstringEncoding ComplexityTheory Relation

private abbrev Colour := Fin 3
private abbrev Mode := Option Colour
private abbrev Word := List ℕ
private abbrev Edges := List (ℕ × ℕ)

private def counter (c : Colour) : ℕ := 4 + c.val

private def pairs : List Word :=
  (List.finRange 3).flatMap fun c =>
    ((List.finRange 3).filter (· ≠ c)).map fun d => [counter c, counter d, 3]

-- All tables fix 0, 1 and 2 and can turn 3 into the final 2. Only the setup table (`none`)
-- can extend the edge list; it leaves counters alone. A colour table must end the list.
private def outputs (m : Mode) (a : ℕ) : List Word :=
  if a < 3 then [[a]]
  else if a = 3 then [2] :: (if m = none then pairs else [])
  else match m with
    | none => [[a]]
    | some c => [0, a] :: (if a = counter c then [[1]] else [])

private def table (m : Mode) : Table :=
  (List.range 7).flatMap fun a => (outputs m a).map (a, ·)

private def grammar : TOLGrammar :=
  (7, (none :: (List.finRange 3).map some).map table, 3)

private theorem table_mem (m : Mode) : table m ∈ grammar.2.1 := by
  apply List.mem_map.mpr
  exact ⟨m, by cases m <;> simp, rfl⟩

private theorem rule {m : Mode} {a : ℕ} {w : Word} (ha : a < 7) :
    (a, w) ∈ table m ↔ w ∈ outputs m a := by
  simp [table, ha]

private theorem wellFormed_grammar : WellFormed grammar := by
  refine ⟨by decide, by decide, ?_⟩
  intro t ht a ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ht
  have hn : outputs m a ≠ [] := by
    unfold outputs
    split_ifs <;> cases m <;> simp
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨w, (rule ha).mpr hw⟩

private theorem epsilonFree_grammar : EpsilonFree grammar := by
  unfold EpsilonFree
  decide

/-! ### Derivations with a prescribed sequence of tables -/

private def Run : List Mode → Word → Word → Prop
  | [], u, w => u = w
  | m :: ms, u, w => ∃ v, TableStep (table m) u v ∧ Run ms v w

variable {ms : List Mode} {m : Mode} {u v w : Word} {a : ℕ}

private theorem run_iff : ReflTransGen (Step grammar) u w ↔ ∃ ms, Run ms u w := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head h _ ih =>
      obtain ⟨t, ht, hstep⟩ := h
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨ms, hms⟩ := ih
      exact ⟨m :: ms, _, hstep, hms⟩
  · rintro ⟨ms, h⟩
    induction ms generalizing u with
    | nil =>
      change u = w at h
      subst w
      exact .refl
    | cons m ms ih =>
      obtain ⟨v, hv, h⟩ := h
      exact (ih h).head ⟨_, table_mem m, hv⟩

private theorem run_one (ha : a < 7) :
    Run (m :: ms) [a] w ↔ ∃ v ∈ outputs m a, Run ms v w := by
  constructor
  · rintro ⟨_, ⟨ws, hw, rfl⟩, h⟩
    cases hw with
    | cons hp ht =>
      cases ht
      exact ⟨_, (rule ha).mp hp, by simpa using h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, ⟨[v], .cons ((rule ha).mpr hv) .nil, by simp⟩, h⟩

private theorem tableStep_append {t : Table} :
    TableStep t (u ++ v) w ↔ ∃ x y, TableStep t u x ∧ TableStep t v y ∧ w = x ++ y := by
  constructor
  · rintro ⟨ws, h, rfl⟩
    have hl := List.forall₂_take u.length h
    have hr := List.forall₂_drop u.length h
    rw [List.take_left] at hl
    rw [List.drop_left] at hr
    exact ⟨_, _, ⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩, by rw [← List.flatten_append, List.take_append_drop]⟩
  · rintro ⟨_, _, ⟨xs, hx, rfl⟩, ⟨ys, hy, rfl⟩, rfl⟩
    exact ⟨xs ++ ys, List.rel_append hx hy, List.flatten_append.symm⟩

private theorem run_append :
    Run ms (u ++ v) w ↔ ∃ x y, Run ms u x ∧ Run ms v y ∧ w = x ++ y := by
  induction ms generalizing u v with
  | nil => simp [Run, eq_comm]
  | cons m ms ih =>
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := tableStep_append.mp hz
      obtain ⟨x', y', hx', hy', rfl⟩ := ih.mp h
      exact ⟨x', y', ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, rfl⟩
    · rintro ⟨x', y', ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, rfl⟩
      exact ⟨_, tableStep_append.mpr ⟨x, y, hx, hy, rfl⟩, ih.mpr ⟨x', y', hx', hy', rfl⟩⟩

private theorem run_fixed (ha : a < 3) : Run ms [a] w ↔ w = [a] := by
  induction ms with
  | nil => exact eq_comm
  | cons m ms ih => rw [run_one (by omega)]; simp [outputs, ha, ih]

/-! ### A counter can stop only on a table of its own colour -/

private def Clean (w : Word) : Prop := ∀ a ∈ w, a < 3

private theorem clean_append : Clean (u ++ v) ↔ Clean u ∧ Clean v := by
  simp [Clean, or_imp, forall_and]

private def unary (i : ℕ) : Word := List.replicate i 0 ++ [1]

private theorem counter_lt (c : Colour) : counter c < 7 := by
  unfold counter
  omega

private theorem run_wait (c : Colour) :
    Run (none :: ms) [counter c] w ↔ Run ms [counter c] w := by
  rw [run_one (counter_lt c)]
  have h : 3 < counter c := by unfold counter; omega
  simp [outputs, h.ne', h.le.not_gt]

private theorem run_colour (c d : Colour) :
    Run (some d :: ms) [counter c] w ↔
      (∃ y, Run ms [counter c] y ∧ w = 0 :: y) ∨ (c = d ∧ w = [1]) := by
  have h : 3 < counter c := by unfold counter; omega
  have he : counter c = counter d ↔ c = d := by simp [counter, Fin.ext_iff]
  have h0 : Run ms [0, counter c] w ↔ ∃ y, Run ms [counter c] y ∧ w = 0 :: y := by
    rw [show [0, counter c] = [0] ++ [counter c] from rfl, run_append]
    simp [run_fixed (a := 0) (by decide)]
  rw [run_one (counter_lt c)]
  simp only [outputs, ite_eq_right h.ne', ite_eq_right h.le.not_gt, he]
  by_cases hc : c = d
  · subst d
    simp [h0, run_fixed (a := 1) (by decide)]
  · simp [hc, h0]

-- Only colour tables advance the common clock. In particular setup steps interspersed
-- among colour steps cannot give different clocks to different occurrences of a vertex.
private theorem counter_sound (c : Colour) (h : Run ms [counter c] w) (hw : Clean w) :
    ∃ i : ℕ, w = unary i ∧ (ms.filterMap id)[i]? = some c := by
  induction ms generalizing w with
  | nil =>
    change [counter c] = w at h
    subst w
    have := hw (counter c) (by simp)
    unfold counter at this
    omega
  | cons m ms ih =>
    cases m with
    | none => simpa using ih ((run_wait c).mp h) hw
    | some d =>
      rcases (run_colour c d).mp h with ⟨y, hy, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨i, rfl, hi⟩ := ih hy (fun a ha => hw a (List.mem_cons_of_mem _ ha))
        exact ⟨i + 1, rfl, hi⟩
      · exact ⟨0, rfl, by simp⟩

private theorem counter_complete {i : ℕ} {c : Colour} (h : (ms.filterMap id)[i]? = some c) :
    Run ms [counter c] (unary i) := by
  induction ms generalizing i with
  | nil => simp at h
  | cons m ms ih =>
    cases m with
    | none => exact (run_wait c).mpr (ih (by simpa using h))
    | some d =>
      rw [run_colour]
      cases i with
      | zero => exact .inr ⟨by simpa using h.symm, rfl⟩
      | succ i => exact .inl ⟨unary i, ih (by simpa using h), rfl⟩

/-! ### Edge lists -/

private def digit (b : Bool) : ℕ := if b then 0 else 1

private def word (es : Edges) : Word := (edgeBits es).map digit ++ [2]

private theorem word_cons (i j : ℕ) (es : Edges) :
    word ((i, j) :: es) = unary i ++ (unary j ++ word es) := by
  simp [word, edgeBits, unary, digit, List.append_assoc]

private theorem word_injective : Function.Injective word := by
  have hd : Function.Injective digit := by decide
  intro es fs h
  have hb := List.map_injective_iff.mpr hd (List.append_cancel_right h)
  simpa [decodeEs_edgeBits] using congrArg decodeEs hb

private theorem word_clean (es : Edges) : Clean (word es) := by
  rw [word, clean_append]
  refine ⟨?_, by simp [Clean]⟩
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  cases b <;> decide

private theorem run_start :
    Run (m :: ms) [3] w ↔ w = [2] ∨ (m = none ∧ ∃ c d : Colour, c ≠ d ∧
      Run ms [counter c, counter d, 3] w) := by
  rw [run_one (by decide)]
  cases m <;> simp [outputs, pairs, run_fixed (a := 2) (by decide), ne_comm]

private def paint (ms : List Mode) (i : ℕ) : Colour := ((ms.filterMap id)[i]?).getD 0

private theorem start_sound (h : Run ms [3] w) (hw : Clean w) :
    ∃ es, w = word es ∧ ColProper (paint ms) es := by
  induction ms generalizing w with
  | nil =>
    change [3] = w at h
    subst w
    exact (lt_irrefl 3 (hw 3 (by simp))).elim
  | cons m ms ih =>
    rcases run_start.mp h with rfl | ⟨rfl, c, d, hcd, hr⟩
    · exact ⟨[], rfl, by simp [ColProper]⟩
    · obtain ⟨x, t, hx, ht, rfl⟩ :=
        (run_append (u := [counter c]) (v := [counter d, 3])).mp hr
      obtain ⟨y, z, hy, hz, rfl⟩ := (run_append (u := [counter d]) (v := [3])).mp ht
      rw [clean_append, clean_append] at hw
      obtain ⟨i, rfl, hi⟩ := counter_sound c hx hw.1
      obtain ⟨j, rfl, hj⟩ := counter_sound d hy hw.2.1
      obtain ⟨es, rfl, he⟩ := ih hz hw.2.2
      refine ⟨(i, j) :: es, (word_cons i j es).symm, ?_⟩
      intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · change paint ms i ≠ paint ms j
        unfold paint
        rw [hi, hj]
        exact hcd
      · exact he e he'

private theorem start_complete {n : ℕ} {es : Edges} (f : ℕ → Colour)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hf : ColProper f es) :
    Run (List.replicate (es.length + 1) none ++ ((List.range n).map f).map some) [3] (word es) := by
  induction es with
  | nil => exact run_start.mpr (.inl rfl)
  | cons e es ih =>
    have he := hb e (by simp)
    let ts : List Mode := List.replicate (es.length + 1) none ++ ((List.range n).map f).map some
    have endpoint (i : ℕ) (hi : i < n) : Run ts [counter (f i)] (unary i) := by
      apply counter_complete
      simp [ts, List.filterMap_append, List.filterMap_map, hi]
    have hs := ih (fun p hp => hb p (List.mem_cons_of_mem _ hp))
      (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    change Run (none :: ts) [3] (word ((e.1, e.2) :: es))
    rw [word_cons]
    refine run_start.mpr (.inr ⟨rfl, f e.1, f e.2, hf e (by simp), ?_⟩)
    exact (run_append (u := [counter (f e.1)]) (v := [counter (f e.2), 3])).mpr
      ⟨_, _, endpoint _ he.1, (run_append (u := [counter (f e.2)]) (v := [3])).mpr
        ⟨_, _, endpoint _ he.2, hs, rfl⟩, rfl⟩

/-! ### A finite-state change of encoding after the reduction to 3-COLOR -/

-- The state records whether the separator after the vertex count has been read.
private def emit (seen : Bool) (b : Bool) : Bool × List Bool :=
  if seen then (true, bitEncode [digit b]) else (!b, [])

private def recode := scan emit (fun _ => bitEncode ([2] : Word))

private theorem recode_graph (n : ℕ) (es : Edges) :
    recode false (encodeE n es) = bitEncode (word es) := by
  have tail (bs : List Bool) : recode true bs = bitEncode (bs.map digit ++ [2]) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change bitEncode [digit b] ++ recode true bs = _
      rw [ih]
      have h : bitEncode [digit b] = delimit (Computability.encodeNat (digit b)) :=
        List.append_nil _
      rw [h]
      rfl
  induction n with
  | zero => exact tail (edgeBits es)
  | succ n ih => exact ih

/-- **SAT reduces to membership for some fixed well-formed, ε-free TOL grammar.** There is a
single grammar for all SAT inputs; the reduction is polynomial-time on encoded words.

Sources:
- [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, 1979 (problem AL19, comment)][gareyJohnson1979computers]
  (not read; unverified).
- [J. van Leeuwen, *The membership question for ETOL-languages is polynomially complete*,
  Information Processing Letters 3 (1975), 138–143 (Corollary 3.2)][vanLeeuwen1975etol]
  (not read; unverified). -/
public theorem exists_fixedGrammar_satReduction :
    ∃ G : TOLGrammar, WellFormed G ∧ EpsilonFree G ∧
      Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (membershipDec G) := by
  refine ⟨grammar, wellFormed_grammar, epsilonFree_grammar, recode false ∘ reduceCol,
    isPolyTime_reduceCol.comp (polyScan _ _ _), fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Function.comp_apply, hx, recode_graph, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper hb]
  simp only [membershipDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨_, f, hf⟩
    exact run_iff.mpr ⟨_, start_complete f bounds hf⟩
  · intro h
    obtain ⟨ms, hr⟩ := run_iff.mp h
    obtain ⟨fs, he, hf⟩ := start_sound hr (word_clean es)
    exact ⟨bounds, paint ms, word_injective he ▸ hf⟩

end MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
