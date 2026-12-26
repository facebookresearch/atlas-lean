/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Interval

/-!
# SAT reduces to shortest common superstring

The reduction from SAT passes through VERTEX-COVER. Each edge produces two strings that
overlap in three symbols. Joining them in either order gives a string that starts and ends
at the corresponding endpoint. Gadgets assigned to the same cover vertex share one boundary
symbol. Conversely, a short superstring gives a cover by charging eight positions per edge
and choosing a representative outside those positions for each used cover vertex.

For the underlying hardness result, see Garey and Johnson (1979), [SR9], and Gallant, Maier
and Storer, “On finding minimal length superstrings” (1980).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring

/-- An instance: the alphabet size `k` (symbols `0, …, k - 1`), the strings of `R`, and the bound
`K`. -/
abbrev ShortestCommonSuperstringInstance := ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: every symbol of every string of `R` is in the alphabet, and
`0 < K`. -/
def WellFormed (i : ShortestCommonSuperstringInstance) : Prop :=
  (∀ x ∈ i.2.1, ∀ c ∈ x, c < i.1) ∧ 0 < i.2.2

/-- Some string over the alphabet, of length at most `K`, contains every string of `R` as a
substring. -/
def ShortestCommonSuperstringFeasible (i : ShortestCommonSuperstringInstance) : Prop :=
  ∃ w : List ℕ, (∀ c ∈ w, c < i.1) ∧ w.length ≤ i.2.2 ∧ ∀ x ∈ i.2.1, x <:+: w

open Classical in
/-- SHORTEST COMMON SUPERSTRING as a decision problem over bitstrings. -/
noncomputable def shortestCommonSuperstringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ShortestCommonSuperstringInstance) x with
  | some i => decide (WellFormed i ∧ ShortestCommonSuperstringFeasible i)
  | none => false

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.BitstringEncoding
open List Function

private structure Edge where
  left : ℕ
  right : ℕ
  mark : ℕ
  deriving DecidableEq

private def endpoint (e : Edge) (b : Bool) : ℕ := if b then e.right else e.left

private def demand (e : Edge) (b : Bool) : List ℕ :=
  [endpoint e b, e.mark, endpoint e b, endpoint e (!b), e.mark, endpoint e (!b)]

private def demands (es : List Edge) : List (List ℕ) :=
  es.flatMap fun e => [demand e false, demand e true]

private theorem mem_demands {es : List Edge} {x : List ℕ} :
    x ∈ demands es ↔ ∃ e ∈ es, ∃ b, x = demand e b := by
  simp only [demands, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact ⟨e, he, false, h⟩
    · exact ⟨e, he, true, h⟩
  · rintro ⟨e, he, b, rfl⟩
    exact ⟨e, he, by cases b <;> simp⟩

private def gadgetTail (e : Edge) (b : Bool) : List ℕ :=
  [e.mark, endpoint e b, endpoint e (!b), e.mark, endpoint e (!b),
    endpoint e b, e.mark, endpoint e b]

private theorem join_at_vertex (v : ℕ) (es : List Edge)
    (hv : ∀ e ∈ es, e.left = v ∨ e.right = v) :
    ∃ w : List ℕ, w.length = 8 * es.length + 1 ∧
      (∀ x ∈ demands es, x <:+: w) ∧
      (∀ a ∈ w, a = v ∨ ∃ e ∈ es, a = e.left ∨ a = e.right ∨ a = e.mark) ∧
      ∃ t, w = v :: t := by
  induction es with
  | nil => exact ⟨[v], rfl, by simp [demands], by simp, [], rfl⟩
  | cons e es ih =>
    obtain ⟨w, hw, hsub, ha, t, rfl⟩ := ih (fun f hf => hv f (by simp [hf]))
    obtain ⟨b, hb⟩ : ∃ b, endpoint e b = v := by
      rcases hv e (by simp) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    refine ⟨v :: gadgetTail e b ++ t, by simp [gadgetTail] at hw ⊢; omega, ?_, ?_, _, rfl⟩
    · intro x hx
      obtain ⟨f, hf, c, rfl⟩ := mem_demands.mp hx
      rcases List.mem_cons.mp hf with h | hf
      · subst f
        have h₀ : demand e b <:+: v :: gadgetTail e b ++ t := by
          exact ⟨[], [endpoint e b, e.mark, endpoint e b] ++ t, by simp [demand, gadgetTail, hb]⟩
        have h₁ : demand e (!b) <:+: v :: gadgetTail e b ++ t := by
          exact ⟨[v, e.mark, v], t, by simp [demand, gadgetTail, hb]⟩
        cases b <;> cases c <;> assumption
      · refine (hsub _ (mem_demands.mpr ⟨f, hf, c, rfl⟩)).trans ?_
        exact ⟨[v, e.mark, v, endpoint e (!b), e.mark, endpoint e (!b), v, e.mark],
          [], by simp [gadgetTail, hb]⟩
    · intro a h
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with (rfl | h) | h
      · exact Or.inl rfl
      · refine Or.inr ⟨e, by simp, ?_⟩
        cases b <;> simp [gadgetTail, endpoint] at h <;> tauto
      · exact (ha a (by simp [h])).imp_right (fun ⟨f, hf, he⟩ => ⟨f, by simp [hf], he⟩)

private theorem cover_word {A : ℕ} (es : List Edge) (vs : List ℕ)
    (he : ∀ e ∈ es, e.left < A ∧ e.right < A ∧ e.mark < A)
    (hv : ∀ v ∈ vs, v < A) (hc : ∀ e ∈ es, e.left ∈ vs ∨ e.right ∈ vs) :
    ∃ w : List ℕ, w.length ≤ 8 * es.length + vs.length ∧
      (∀ x ∈ demands es, x <:+: w) ∧ ∀ a ∈ w, a < A := by
  induction vs generalizing es with
  | nil =>
    have hes : es = [] := by
      cases es with
      | nil => rfl
      | cons e es => simpa using hc e (by simp)
    subst es
    exact ⟨[], by simp, by simp [demands], by simp⟩
  | cons v vs ih =>
    let p : Edge → Bool := fun e => e.left == v || e.right == v
    obtain ⟨u, hu, huf, hua, _⟩ := join_at_vertex v (es.filter p) (by
      intro e h
      simpa [p] using (List.mem_filter.mp h).2)
    obtain ⟨w, hw, hwf, hwa⟩ := ih (es.filter (fun e => !(p e)))
      (fun e h => he e (List.mem_filter.mp h).1) (fun a h => hv a (by simp [h])) (by
        intro e h
        obtain ⟨h₁, h₂⟩ := List.mem_filter.mp h
        have hn : e.left ≠ v ∧ e.right ≠ v := by simpa [p] using h₂
        simpa [hn.1, hn.2] using hc e h₁)
    refine ⟨u ++ w, ?_, ?_, ?_⟩
    · have hsum (l : List Edge) :
          (l.filter p).length + (l.filter (fun e => !(p e))).length = l.length := by
        induction l with
        | nil => rfl
        | cons e l ih => cases h : p e <;> simp [h] <;> omega
      have hsum := hsum es
      simp only [List.length_append, List.length_cons]
      omega
    · intro x h
      obtain ⟨e, h₁, b, rfl⟩ := mem_demands.mp h
      cases hb : p e
      · exact (hwf _ (mem_demands.mpr ⟨e, List.mem_filter.mpr ⟨h₁, by simp [hb]⟩, b, rfl⟩)).trans
          ⟨u, [], by simp⟩
      · exact (huf _ (mem_demands.mpr ⟨e, List.mem_filter.mpr ⟨h₁, hb⟩, b, rfl⟩)).trans
          ⟨[], w, by simp⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases hua a ha with rfl | ⟨e, h, rfl | rfl | rfl⟩
        · exact hv _ (by simp)
        · exact (he e (List.mem_filter.mp h).1).1
        · exact (he e (List.mem_filter.mp h).1).2.1
        · exact (he e (List.mem_filter.mp h).1).2.2
      · exact hwa a ha

private theorem occurrence {w : List ℕ} {e : Edge} {b : Bool} (h : demand e b <:+: w) :
    ∃ i, i + 6 ≤ w.length ∧ ∀ j : Fin 6, w[i + j.val]?.getD 0 = (demand e b)[j.val]?.getD 0 := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, by simp [demand], ?_⟩
  intro j
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  have hj : j.val < (demand e b).length := j.isLt
  simp [List.getElem?_append_left hj]

private theorem separated {n : ℕ} {w : List ℕ} {e f : Edge} {b c : Bool} {i j : ℕ}
    (he : ∀ d, endpoint e d < n) (hn : n ≤ f.mark)
    (hi : ∀ q : Fin 6, w[i + q.val]?.getD 0 = (demand e b)[q.val]?.getD 0)
    (hj : ∀ q : Fin 6, w[j + q.val]?.getD 0 = (demand f c)[q.val]?.getD 0)
    (hij : i ≤ j) :
    (i = j ∧ e.mark = f.mark ∧ endpoint e b = endpoint f c) ∨
      (i + 3 = j ∧ e.mark = f.mark) ∨ i + 5 ≤ j := by
  by_cases h : i + 5 ≤ j
  · exact Or.inr (Or.inr h)
  have hd : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, (hi 1).symm.trans (hj 1), (hi 0).symm.trans (hj 0)⟩
  · have hh : endpoint e b = f.mark := (hi 2).symm.trans (hj 1)
    have := he b
    omega
  · have hh : endpoint e (!b) = f.mark := (hi 3).symm.trans (hj 1)
    have := he (!b)
    omega
  · exact Or.inr (Or.inl ⟨rfl, (hi 4).symm.trans (hj 1)⟩)
  · have hh : endpoint e (!b) = f.mark := (hi 5).symm.trans (hj 1)
    have := he (!b)
    omega

-- A joined pair charges eight positions after its start. A split pair charges
-- the four interior positions of each occurrence. A charged start must be the
-- right boundary of an earlier joined pair with the same endpoint.
private theorem cover_of_word {n : ℕ} {es : List Edge} {w : List ℕ}
    (hd : es.Nodup) (hv : ∀ e ∈ es, e.left < n ∧ e.right < n ∧ e.left ≠ e.right)
    (hm : ∀ e ∈ es, n ≤ e.mark)
    (hmark : ∀ e ∈ es, ∀ f ∈ es, e.mark = f.mark → e = f)
    (hw : ∀ x ∈ demands es, x <:+: w) :
    ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ 8 * es.length + s.card ≤ w.length ∧
      ∀ e ∈ es, e.left ∈ s ∨ e.right ∈ s := by
  classical
  let E := {e // e ∈ es}
  have fits (e : E) (b : Bool) := occurrence (hw _ (mem_demands.mpr ⟨e, e.2, b, rfl⟩))
  let pos (e : E) (b : Bool) := (fits e b).choose
  have size (e : E) (b : Bool) : pos e b + 6 ≤ w.length := (fits e b).choose_spec.1
  have reads (e : E) (b : Bool) := (fits e b).choose_spec.2
  have low (e : E) (b : Bool) : endpoint e b < n := by
    cases b
    · exact (hv e e.2).1
    · exact (hv e e.2).2.1
  have apart {e f : E} {b c : Bool} (h : pos e b ≤ pos f c) :
      (pos e b = pos f c ∧ e = f ∧ endpoint e b = endpoint f c) ∨
        (pos e b + 3 = pos f c ∧ e = f) ∨ pos e b + 5 ≤ pos f c := by
    have hh := separated (low e) (hm f f.2) (reads e b) (reads f c) h
    rcases hh with ⟨hp, hm', hb⟩ | ⟨hp, hm'⟩ | hp
    · exact Or.inl ⟨hp, Subtype.ext (hmark e e.2 f f.2 hm'), hb⟩
    · exact Or.inr (Or.inl ⟨hp, Subtype.ext (hmark e e.2 f f.2 hm')⟩)
    · exact Or.inr (Or.inr hp)
  have ne (e : E) : pos e false ≠ pos e true := by
    intro h
    rcases apart (e := e) (f := e) (b := false) (c := true) h.le with
      ⟨_, _, he⟩ | ⟨h', _⟩ | h'
    · exact (hv e e.2).2.2 he
    · omega
    · omega
  let joined (e : E) := pos e false + 3 = pos e true ∨ pos e true + 3 = pos e false
  let live (e : E) (b : Bool) := ¬ joined e ∨ pos e b < pos e (!b)
  let width (e : E) := if joined e then 8 else 4
  have next {e : E} {b : Bool} (hl : live e b) (hj : joined e) :
      pos e (!b) = pos e b + 3 := by
    have h := hl.resolve_left (not_not_intro hj)
    cases b <;> simp only [joined, Bool.not_false, Bool.not_true] at h hj ⊢ <;> omega
  have ordered {e f : E} {b c : Bool} (he : live e b) (hf : live f c)
      (h : pos e b < pos f c) :
      pos e b + width e ≤ pos f c ∧
        (pos e b + width e = pos f c → endpoint e b = endpoint f c) := by
    have gap : pos e b + 5 ≤ pos f c := by
      rcases apart (e := e) (f := f) (b := b) (c := c) h.le with
        ⟨h', _, _⟩ | ⟨h', hef⟩ | h'
      · omega
      · subst f
        have hj : joined e := by cases b <;> cases c <;> unfold joined <;> omega
        have hl := hf.resolve_left (not_not_intro hj)
        cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] at hl <;> omega
      · exact h'
    by_cases hj : joined e
    · have hnext := next he hj
      have hn : pos e (!b) < pos f c := by omega
      have hgap : pos e (!b) + 5 ≤ pos f c := by
        rcases apart (e := e) (f := f) (b := !b) (c := c) hn.le with
          ⟨h', _, _⟩ | ⟨h', rfl⟩ | h'
        · omega
        · cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] at hnext h' <;> omega
        · exact h'
      simp only [width, ite_eq_left hj]
      refine ⟨by omega, fun hp => ?_⟩
      have hr := reads e (!b) 5
      have hs := reads f c 0
      change w[pos e (!b) + 5]?.getD 0 = endpoint e (!(!b)) at hr
      change w[pos f c + 0]?.getD 0 = endpoint f c at hs
      rw [Bool.not_not, show pos e (!b) + 5 = pos f c + 0 by omega] at hr
      exact hr.symm.trans hs
    · simp only [width, ite_eq_right hj]
      exact ⟨by omega, fun hp => by omega⟩
  have start_inj {e f : E} {b c : Bool} (h : pos e b = pos f c) : e = f ∧ b = c := by
    rcases apart (e := e) (f := f) (b := b) (c := c) h.le with
      ⟨_, hef, _⟩ | ⟨h', _⟩ | h'
    · subst f
      have hne := ne e
      exact ⟨rfl, by cases b <;> cases c <;> first | rfl | omega⟩
    · omega
    · omega
  let pieces (e : E) := Finset.univ.filter (live e)
  let interval (e : E) (b : Bool) := Finset.Ioc (pos e b) (pos e b + width e)
  let charge (e : E) := (pieces e).biUnion (interval e)
  let used := (es.toFinset.attach).biUnion fun e => charge ⟨e, List.mem_toFinset.mp e.2⟩
  have disj {e f : E} {b c : Bool} (he : live e b) (hf : live f c)
      (hne : e ≠ f ∨ b ≠ c) : Disjoint (interval e b) (interval f c) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have ha := Finset.mem_Ioc.mp hx
    have hb := Finset.mem_Ioc.mp hy
    rcases lt_trichotomy (pos e b) (pos f c) with h | h | h
    · have := (ordered he hf h).1
      omega
    · exact hne.elim (fun h' => h' (start_inj h).1) (fun h' => h' (start_inj h).2)
    · have := (ordered hf he h).1
      omega
  have card_charge (e : E) : (charge e).card = 8 := by
    rw [Finset.card_biUnion (fun b hb c hc hbc =>
      disj (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2 (Or.inr hbc))]
    have hi (b : Bool) : (interval e b).card = width e := by simp [interval]
    simp only [hi, Finset.sum_const, smul_eq_mul]
    change (pieces e).card * width e = 8
    by_cases hj : joined e
    · rcases hj with h | h
      · have hp : pieces e = {false} := by
          ext b
          cases b <;> simp [pieces, live, joined, h] <;> omega
        simp [hp, width, joined, h]
      · have hp : pieces e = {true} := by
          ext b
          cases b <;> simp [pieces, live, joined, h] <;> omega
        simp [hp, width, joined, h]
    · simp [pieces, live, width, hj]
  have card_used : used.card = 8 * es.length := by
    rw [Finset.card_biUnion]
    · simp [card_charge, List.toFinset_card_of_nodup hd, Nat.mul_comm]
    · intro e _ f _ h
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨b, hb, hb'⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨c, hc, hc'⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp
        (disj (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
          (Or.inl (fun h' => h (Subtype.ext (congrArg (fun z : E => z.val) h'))))) hb' hc'
  have used_lt : used ⊆ Finset.range w.length := by
    intro x hx
    obtain ⟨e, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.mp hx
    let f : E := ⟨e, List.mem_toFinset.mp e.2⟩
    have hpos : x ≤ pos f b + width f := (Finset.mem_Ioc.mp hx).2
    apply Finset.mem_range.mpr
    by_cases h : joined f
    · have hn := next (e := f) (b := b) (Finset.mem_filter.mp hb).2 h
      have hs := size f (!b)
      simp [width, h] at hpos
      omega
    · have hs := size f b
      simp [width, h] at hpos
      omega
  let seen := (Finset.range n).filter fun v => ∃ e : E, ∃ b, live e b ∧ v = endpoint e b
  have free (p : ℕ) (e : E) (b : Bool) (hl : live e b) (hp : pos e b = p) :
      ∃ q ∈ Finset.range w.length \ used, w[q]?.getD 0 = endpoint e b := by
    induction p using Nat.strong_induction_on generalizing e b with
    | ind p ih =>
      by_cases hu : p ∈ used
      · obtain ⟨f, _, hu⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp hu
        let g : E := ⟨f, List.mem_toFinset.mp f.2⟩
        have hgc : live g c := (Finset.mem_filter.mp hc).2
        have hpos : pos g c < p ∧ p ≤ pos g c + width g := Finset.mem_Ioc.mp hu
        have ho := ordered hgc hl (by omega : pos g c < pos e b)
        obtain ⟨q, hq, hread⟩ := ih (pos g c) hpos.1 g c hgc rfl
        exact ⟨q, hq, hread.trans (ho.2 (by omega))⟩
      · have hr := reads e b 0
        change w[pos e b + 0]?.getD 0 = endpoint e b at hr
        have hs := size e b
        exact ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩, by
          simpa [hp] using hr⟩
  let unused := Finset.range w.length \ used
  have reps : seen ⊆ unused.image (fun q => w[q]?.getD 0) := by
    intro v hv
    obtain ⟨_, e, b, hl, rfl⟩ := Finset.mem_filter.mp hv
    obtain ⟨q, hq, hr⟩ := free (pos e b) e b hl rfl
    exact Finset.mem_image.mpr ⟨q, hq, hr⟩
  have hcard : seen.card ≤ (Finset.range w.length \ used).card :=
    (Finset.card_le_card reps).trans Finset.card_image_le
  refine ⟨seen, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset used_lt, Finset.card_range, card_used] at hcard
    have hle := Finset.card_le_card used_lt
    rw [Finset.card_range, card_used] at hle
    omega
  · intro e he
    let f : E := ⟨e, he⟩
    have mem (b : Bool) (hb : live f b) : endpoint e b ∈ seen :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (low f b), f, b, hb, rfl⟩
    rcases lt_or_gt_of_ne (ne f) with h | h
    · exact Or.inl (mem false (Or.inr h))
    · exact Or.inr (mem true (Or.inr h))

private def toEdge (n : ℕ) (p : ℕ × ℕ) : Edge :=
  ⟨p.1, p.2, n + (p.1 * n + p.2)⟩

private def edges (n : ℕ) (f : ℕ × ℕ → Bool) : List Edge :=
  ((pairs n).filter f).map (toEdge n)

private def instanceOf (k n : ℕ) (f : ℕ × ℕ → Bool) : ShortestCommonSuperstringInstance :=
  let es := edges n f
  (n + n * n, demands es, max 1 (8 * es.length + k))

private theorem edge_spec {n : ℕ} {f : ℕ × ℕ → Bool} {e : Edge} (he : e ∈ edges n f) :
    e.left < e.right ∧ e.right < n ∧ f (e.left, e.right) = true ∧
      e.mark = n + (e.left * n + e.right) := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp he
  obtain ⟨hp, hb⟩ := List.mem_filter.mp hij
  obtain ⟨hi, hj⟩ := mem_pairs.mp hp
  exact ⟨hi, hj, hb, rfl⟩

private theorem edge_mem {n : ℕ} {f : ℕ × ℕ → Bool} {i j : ℕ}
    (hi : i < j) (hj : j < n) (hb : f (i, j) = true) :
    toEdge n (i, j) ∈ edges n f :=
  List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_pairs.mpr ⟨hi, hj⟩, hb⟩, rfl⟩

private theorem mark_bound {n i j : ℕ} (hi : i < n) (hj : j < n) :
    n + (i * n + j) < n + n * n := by
  have hg := Nat.mul_le_mul_right n (show i + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at hg
  omega

private theorem marker_inj {n : ℕ} {f : ℕ × ℕ → Bool} {e g : Edge}
    (he : e ∈ edges n f) (hg : g ∈ edges n f) (h : e.mark = g.mark) : e = g := by
  obtain ⟨he₁, he₂, _, he₃⟩ := edge_spec he
  obtain ⟨hg₁, hg₂, _, hg₃⟩ := edge_spec hg
  have hsum : e.left * n + e.right = g.left * n + g.right := by omega
  have hright := congrArg (fun a => a % n) hsum
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he₂, Nat.mod_eq_of_lt hg₂] at hright
  have hleft : e.left = g.left := by
    have hh : e.left * n = g.left * n := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hh
  cases e
  cases g
  simp_all

private theorem instanceOf_wellFormed (k n : ℕ) (f : ℕ × ℕ → Bool) :
    WellFormed (instanceOf k n f) := by
  refine ⟨?_, by simp [instanceOf]⟩
  intro x hx a ha
  obtain ⟨e, he, b, rfl⟩ := mem_demands.mp hx
  obtain ⟨hi, hj, _, hm⟩ := edge_spec he
  have hl : e.left < n + n * n := by omega
  have hr : e.right < n + n * n := by omega
  have hmark : e.mark < n + n * n := by
    rw [hm]
    exact mark_bound (hi.trans hj) hj
  change a < n + n * n
  cases b <;> simp [demand, endpoint] at ha <;> omega

private theorem instanceOf_correct {k n : ℕ} (hk : k ≤ n) (f : ℕ × ℕ → Bool) :
    vertexCoverDec (encodeKG k n ((pairs n).map f)) = true ↔
      ShortestCommonSuperstringFeasible (instanceOf k n f) := by
  classical
  rw [vertexCoverDec, kgDec_encodeKG_eq_true]
  simp only [List.length_map, true_and]
  constructor
  · rintro ⟨s, hs, hc⟩
    let vs := (s.image Fin.val).toList
    have hv : ∀ v ∈ vs, v < n + n * n := by
      intro v hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hv)
      have := v.isLt
      omega
    obtain ⟨w, hw, hdem, hsym⟩ := cover_word (edges n f) vs (by
      intro e he
      obtain ⟨hi, hj, _, hm⟩ := edge_spec he
      refine ⟨by omega, by omega, ?_⟩
      rw [hm]
      exact mark_bound (hi.trans hj) hj) hv (by
        intro e he
        obtain ⟨hi, hj, hb, _⟩ := edge_spec he
        let i : Fin n := ⟨e.left, hi.trans hj⟩
        let j : Fin n := ⟨e.right, hj⟩
        have h : (toGraph n ((pairs n).map f)).Adj i j :=
          ⟨fun h => hi.ne (congrArg Fin.val h), (adjBits_map_pairs f hi hj).trans hb⟩
        exact (hc h).imp
          (fun hi => Finset.mem_toList.mpr (Finset.mem_image_of_mem Fin.val hi))
          (fun hj => Finset.mem_toList.mpr (Finset.mem_image_of_mem Fin.val hj)))
    have hvlen : vs.length = k := by
      simp [vs, Finset.card_image_of_injective _ Fin.val_injective, hs]
    have hlen : w.length ≤ 8 * (edges n f).length + k := hvlen ▸ hw
    exact ⟨w, hsym, hlen.trans (le_max_right _ _), hdem⟩
  · rintro ⟨w, _, hw, hd⟩
    by_cases hes : edges n f = []
    · obtain ⟨s, _, hcard⟩ := Finset.exists_superset_card_eq
        (s := (∅ : Finset (Fin n))) (by simp : (∅ : Finset (Fin n)).card ≤ k) (by simpa using hk)
      refine ⟨s, hcard, fun i j h => ?_⟩
      rcases lt_or_gt_of_ne (fun h' => h.1 (Fin.ext h')) with hij | hij
      · have hb := (adjBits_map_pairs f hij j.isLt).symm.trans h.2
        have hh := edge_mem hij j.isLt hb
        simp [hes] at hh
      · have hb := (adjBits_map_pairs f hij i.isLt).symm.trans
          ((adjBits_comm _ _ _ _).trans h.2)
        have hh := edge_mem hij i.isLt hb
        simp [hes] at hh
    have hnodup : (edges n f).Nodup :=
      ((pairs_nodup n).filter f).map (fun p q hp => by
        exact Prod.ext (congrArg Edge.left hp) (congrArg Edge.right hp))
    obtain ⟨t, _, ht, hc⟩ := cover_of_word hnodup (by
      intro e he
      obtain ⟨hi, hj, _, _⟩ := edge_spec he
      exact ⟨hi.trans hj, hj, hi.ne⟩) (by
        intro e he
        rw [(edge_spec he).2.2.2]
        omega) (fun _ he _ hg => marker_inj he hg) hd
    have hlen : 0 < (edges n f).length := List.length_pos_iff.mpr hes
    have hcard : t.card ≤ k := by
      change w.length ≤ max 1 (8 * (edges n f).length + k) at hw
      omega
    let u := Finset.univ.filter fun i : Fin n => i.val ∈ t
    have hu : u.card ≤ t.card := Finset.card_le_card_of_injOn Fin.val
      (fun i hi => (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
    obtain ⟨s, hsub, hs⟩ := Finset.exists_superset_card_eq (hu.trans hcard) (by simpa using hk)
    refine ⟨s, hs, fun i j h => ?_⟩
    have ordered (i j : Fin n) (hij : i.val < j.val)
        (hb : adjBits n ((pairs n).map f) i j = true) : i ∈ s ∨ j ∈ s := by
      rw [adjBits_map_pairs f hij j.isLt] at hb
      exact (hc _ (edge_mem hij j.isLt hb)).imp
        (fun hi => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
        (fun hj => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    rcases lt_or_gt_of_ne (fun h' => h.1 (Fin.ext h')) with hij | hij
    · exact ordered i j hij h.2
    · exact (ordered j i hij ((adjBits_comm _ _ _ _).trans h.2)).symm

/-! ### Encoding the reduction -/

open Computability MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)

private def expand (f : Bool → Bits) : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), f b)) (fun _ => []) ()

private theorem expand_eq (f : Bool → Bits) (w : Bits) : expand f w = w.flatMap f := by
  induction w <;> simp_all [expand, scan]

private theorem polyExpand (f : Bool → Bits) : IsPolyTime (expand f) := polyScan _ _ _

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) := by
  have hid : expand (fun b => [b]) = id := by
    funext x
    simp [expand_eq]
  rw [← hid]
  exact polyExpand _

private theorem expand_length (c : Bits) (w : Bits) :
    (expand (fun _ => c) w).length = c.length * w.length := by
  induction w <;> simp_all [expand_eq, Nat.mul_succ, Nat.add_comm]

-- Read or skip the first unary field of a graph instance.
private def unaryField (keep : Bool) :=
  scan (fun (q : Option Unit) b =>
    match q with
    | none => (none, if keep then [] else [b])
    | some () => if b then (some (), if keep then [true] else []) else (none, []))
    (fun _ => []) (some ())

private theorem unaryField_eq (keep : Bool) (n : ℕ) (r : Bits) :
    unaryField keep (List.replicate n true ++ false :: r) =
      if keep then List.replicate n true else r := by
  have h (r : Bits) :
      scan (fun (q : Option Unit) b => match q with
        | none => (none, if keep then [] else [b])
        | some () => if b then (some (), if keep then [true] else []) else (none, []))
        (fun _ => []) none r = if keep then [] else r := by
    induction r <;> cases keep <;> simp_all [scan]
  induction n with
  | zero => simpa [unaryField, scan] using h r
  | succ n ih =>
    cases keep <;> simp_all [unaryField, List.replicate_succ, scan]

private theorem polyUnaryField (keep : Bool) : IsPolyTime (unaryField keep) := polyScan _ _ _

private theorem polyBinaryCount : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  have framed : IsPolyTime (fun x : Bits => delimit (encodeNat x.length) ++ []) := by
    apply Host.isPolyTime_reduction (c := UnaryNat.component true)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := .emit .hv) (done := .done) (Equiv.refl Bool) _
      (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro x
    let initTapes := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k)))
      EmitSS.K.A (x.map (fun _ => EmitSS.U))
    obtain ⟨s, run, result, _⟩ := UnaryNat.run_framed x.length [] false initTapes
      (by simp [initTapes, MetaMathlibExt.TM2Program.cnt, List.map_const'])
      (by simp [initTapes]) (by simp [initTapes]) (by simp [initTapes])
    exact ⟨false, s, by simpa [initTapes] using run, by simpa using result⟩
  simpa only [Function.comp_def, firstFrame_delimit] using framed.comp polyFirstFrame

private theorem decode_encode (n : ℕ) : decodeNat (encodeNat n) = n := by
  have h := bitDecode_bitEncode n
  change some (decodeNat (encodeNat n)) = some n at h
  exact Option.some.inj h

private def frameGet (i : ℕ) (s : Bits) : Bits := firstFrame (afterFrame^[i] s)
private def frameDrop (i : ℕ) (s : Bits) : Bits := afterFrame^[i] s

private theorem polyFrameDrop (i : ℕ) : IsPolyTime (frameDrop i) := by
  induction i with
  | zero => exact polyIdentity
  | succ i ih =>
    unfold frameDrop at *
    rw [Function.iterate_succ]
    exact polyAfterFrame.comp ih

private theorem polyFrameGet (i : ℕ) : IsPolyTime (frameGet i) :=
  (polyFrameDrop i).comp polyFirstFrame

private theorem frameGet_next (i : ℕ) (a r : Bits) :
    frameGet (i + 1) (delimit a ++ r) = frameGet i r := by
  simp [frameGet, Function.iterate_succ_apply, afterFrame_delimit]

private theorem frameDrop_next (i : ℕ) (a r : Bits) :
    frameDrop (i + 1) (delimit a ++ r) = frameDrop i r := by
  simp [frameDrop, Function.iterate_succ_apply, afterFrame_delimit]

private theorem encode_demands_append (es fs : List Edge) :
    bitEncode (demands (es ++ fs)) = bitEncode (demands es) ++ bitEncode (demands fs) := by
  simp [demands, bitEncode_eq_flatMap, List.flatMap_append]

private def emitEdge (ns is js : Bits) : Bits :=
  bitEncode (demands [toEdge ns.length (is.length, js.length)])

private theorem polyEmitEdge {ns is js : Bits → Bits}
    (hn : IsPolyTime ns) (hi : IsPolyTime is) (hj : IsPolyTime js) :
    IsPolyTime (fun x => emitEdge (ns x) (is x) (js x)) := by
  have hn' := hn.comp polyBinaryCount
  have hi' := hi.comp polyBinaryCount
  have hj' := hj.comp polyBinaryCount
  have hp := polyEncodeMul hi' hn'
  have hp' : IsPolyTime (fun x => encodeNat ((is x).length * (ns x).length)) := by
    simpa only [Function.comp_apply, decode_encode] using hp
  have h₁ := polyEncodeAdd hp' hj'
  have h₁' : IsPolyTime (fun x => encodeNat ((is x).length * (ns x).length + (js x).length)) := by
    simpa only [Function.comp_apply, decode_encode] using h₁
  have hm := polyEncodeAdd hn' h₁'
  have hm' : IsPolyTime (fun x => encodeNat ((ns x).length +
      ((is x).length * (ns x).length + (js x).length))) := by
    simpa only [Function.comp_apply, decode_encode] using hm
  have a := hi'.comp polyDelimit
  have b := hj'.comp polyDelimit
  have m := hm'.comp polyDelimit
  have word {a b m : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) (hm : IsPolyTime m) :=
    (polyAppend ha (polyAppend hm (polyAppend ha (polyAppend hb (polyAppend hm hb))))).comp
      polyDelimit
  simpa [emitEdge, demands, demand, endpoint, toEdge, bitEncode_eq_flatMap, Function.comp_def] using
    polyAppend (word a b m) (word b a m)

private def state (ns is js bits output : Bits) : Bits :=
  delimit ns ++ (delimit is ++ (delimit js ++ (delimit bits ++ output)))

private def advance (s : Bits) : Bits :=
  let field := fun i => frameGet i s
  if (field 3).isEmpty then s else
    let stepRow := (field 2).length ≤ (field 1).length + 1
    let i := if stepRow then true :: field 1 else field 1
    let j := (if stepRow then field 0 else field 2).tail
    let chunk := if (field 3).headD false then emitEdge (field 0) (field 1) (field 2) else []
    state (field 0) i j (field 3).tail (frameDrop 4 s ++ chunk)

private theorem polyAdvance : IsPolyTime advance := by
  have inc := polyAppend (polyConst [true]) (polyFrameGet 1)
  have last := (polyPair inc (polyFrameGet 2)).comp polyLengthLe
  have chunk := polyIte (polyHead (polyFrameGet 3))
    (polyEmitEdge (polyFrameGet 0) (polyFrameGet 1) (polyFrameGet 2)) (polyConst [])
  have body := polyPack ((polyFrameGet 3).comp polyTail) (polyAppend (polyFrameDrop 4) chunk)
  have col := (polyIte last (polyFrameGet 0) (polyFrameGet 2)).comp polyTail
  unfold advance
  simpa only [Function.comp_def, List.singleton_append, List.length_cons, decide_eq_true_eq,
    id_eq, state] using polyIte ((polyFrameGet 3).comp polyIsEmpty) polyIdentity
    (polyPack (polyFrameGet 0) (polyPack (polyIte last inc (polyFrameGet 1))
      (polyPack col body)))

-- Writing into a fixed-size tape gives the uniform length bound needed for iteration.
private def writeTape (s : Bits) : Bits :=
  List.zipWith xor (delimit (advance (firstFrame s)) ++ s) (expand (fun _ => [false]) s)

private theorem writeTape_length (s : Bits) : (writeTape s).length = s.length := by
  simp [writeTape, expand_length]

private theorem polyWriteTape : IsPolyTime writeTape := by
  exact (polyPair (polyAppend ((polyFirstFrame.comp polyAdvance).comp polyDelimit) polyIdentity)
    (polyExpand _)).comp ZipXor.isPolyTime_zipWith_xor

private theorem writeTape_read {s : Bits}
    (h : (delimit (advance (firstFrame s))).length ≤ s.length) :
    firstFrame (writeTape s) = advance (firstFrame s) := by
  have zeros (u : Bits) : expand (fun _ => [false]) u = List.replicate u.length false := by
    induction u <;> simp_all [expand, scan, List.replicate_succ]
  have prefixFits (p r : Bits) (k : ℕ) (hk : p.length ≤ k) :
      ∃ t, List.zipWith xor (p ++ r) (List.replicate k false) = p ++ t := by
    induction p generalizing k with
    | nil => exact ⟨_, rfl⟩
    | cons b p ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        obtain ⟨t, ht⟩ := ih k (by simpa using hk)
        exact ⟨t, by simp [List.replicate_succ, ht]⟩
  rw [writeTape, zeros]
  obtain ⟨t, ht⟩ := prefixFits _ s s.length h
  rw [ht, firstFrame_delimit]

private def emitted (s : Bits) : Bits :=
  frameDrop 4 (firstFrame (writeTape^[(bitEncode s).length + 1] s))

private theorem polyEmitted : IsPolyTime emitted := by
  have h := polyWriteTape.iterate 0 (fun s => by simp [length_bitEncode_bits, writeTape_length])
  exact (h.comp polyFirstFrame).comp (polyFrameDrop 4)

private def row (i j : ℕ) := (List.range' (i + 1) (j - i)).reverse.map (i, ·)

private def remaining (n i j : ℕ) :=
  row i j ++ (List.range' (i + 1) (n - (i + 1))).flatMap (fun k => row k (n - 1))

private theorem remaining_start (n : ℕ) : remaining n 0 (n - 1) = pairs n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold remaining pairs
    have h (i : ℕ) : ((List.range (n + 1)).reverse.filter (i < ·)).map (i, ·) =
        row i n := by
      rw [List.filter_reverse, EmitSS.filter_range_lt]
      simp [row, show n + 1 - (i + 1) = n - i by omega]
    simp only [h]
    rw [List.range_eq_range', List.range'_succ, List.flatMap_cons]
    rfl

private theorem remaining_step {n i j : ℕ} (hij : i < j) (hj : j < n) :
    remaining n i j = (i, j) ::
      if j ≤ i + 1 then remaining n (i + 1) (n - 1) else remaining n i (j - 1) := by
  have hr : row i j = (i, j) :: row i (j - 1) := by
    unfold row
    rw [show j - i = (j - 1 - i) + 1 by omega, List.range'_concat]
    simp [show i + 1 + (j - 1 - i) = j by omega]
  rw [remaining, hr, List.cons_append]
  split
  next h =>
    rw [show j - 1 = i by omega, row, Nat.sub_self, List.range'_zero,
      List.reverse_nil, List.map_nil, List.nil_append]
    rw [show n - (i + 1) = n - (i + 2) + 1 by omega, List.range'_succ, List.flatMap_cons]
    rfl
  next => rfl

private def activeEdges (n : ℕ) (f : ℕ × ℕ → Bool) (ps : List (ℕ × ℕ)) : List Edge :=
  (ps.filter f).map (toEdge n)

private theorem frameGet_state (a b c d out : Bits) :
    frameGet 0 (state a b c d out) = a ∧ frameGet 1 (state a b c d out) = b ∧
    frameGet 2 (state a b c d out) = c ∧ frameGet 3 (state a b c d out) = d ∧
    frameDrop 4 (state a b c d out) = out := by
  simp [state, frameGet, frameDrop, firstFrame_delimit,
    afterFrame_delimit, Function.iterate_succ_apply]

private def countState (n i j : ℕ) (bs out : Bits) : Bits :=
  state (List.replicate n true) (List.replicate i true) (List.replicate j true) bs out

private theorem advance_countState (n i j : ℕ) (b : Bool) (bs out : Bits) :
    advance (countState n i j (b :: bs) out) =
      countState n (if j ≤ i + 1 then i + 1 else i)
        (if j ≤ i + 1 then n - 1 else j - 1) bs
        (out ++ if b then bitEncode (demands [toEdge n (i, j)]) else []) := by
  obtain ⟨hn, hi, hj, hb, ho⟩ := frameGet_state (List.replicate n true) (List.replicate i true)
    (List.replicate j true) (b :: bs) out
  simp only [countState] at *
  simp only [advance, hn, hi, hj, hb, ho]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_replicate,
    List.tail_cons, List.headD_cons, emitEdge]
  split <;> simp [*, List.replicate_succ, List.tail_replicate]

private theorem advance_end (n i j : ℕ) (out : Bits) :
    advance (countState n i j [] out) = countState n i j [] out := by
  have h := (frameGet_state (List.replicate n true) (List.replicate i true)
    (List.replicate j true) [] out).2.2.2.1
  simp [advance, countState, h]

private theorem emit_length {n i j : ℕ} (hi : i < j) (hj : j < n) :
    (bitEncode (demands [toEdge n (i, j)])).length ≤ 64 * n + 60 := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hmark : n + (i * n + j) < 2 ^ (2 * n + 2) := by
    have hm := mark_bound (hi.trans hj) hj
    have hp := Nat.mul_lt_mul_of_lt_of_lt hn hn
    rw [show 2 * n + 2 = n + n + 2 by omega, pow_add, pow_add]
    nlinarith [Nat.one_le_pow n 2 (by decide)]
  have ha := EmitSS.encodeNat_length_le i
  have hb := EmitSS.encodeNat_length_le j
  have hc : (encodeNat (n + (i * n + j))).length ≤ 2 * n + 2 := by
    rw [length_encodeNat, Nat.size_le]
    exact hmark
  simp only [demands, demand, endpoint, toEdge, Bool.false_eq_true,
    ↓reduceIte, Bool.not_false, Bool.not_true, bitEncode_eq_flatMap, bitEncode_nat,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, length_delimit]
  omega

private theorem countState_length (n i j : ℕ) (bs out : Bits) :
    (countState n i j bs out).length = 2 * (n + i + j + bs.length) + 4 + out.length := by
  simp [countState, state, List.length_append, length_delimit]
  omega

private theorem loop_correct (n : ℕ) (f : ℕ × ℕ → Bool) (ps : List (ℕ × ℕ))
    (i j fuel : ℕ) (out s : Bits)
    (hps : remaining n i j = ps) (hj : j < n ∨ j = 0 ∧ n = 0)
    (hcursor : i < j ∨ j = n - 1)
    (hread : firstFrame s = countState n i j (ps.map f) out)
    (hspace : (delimit (firstFrame s)).length + (136 * n + 130) * ps.length ≤ s.length)
    (hfuel : ps.length ≤ fuel) :
    frameDrop 4 (firstFrame (writeTape^[fuel] s)) =
      out ++ bitEncode (demands (activeEdges n f ps)) := by
  induction ps generalizing i j fuel out s with
  | nil =>
    have horig : firstFrame s = countState n i j [] out := hread
    have hlen (k : ℕ) : (writeTape^[k] s).length = s.length := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', writeTape_length, ih]
    have hfix (k : ℕ) : firstFrame (writeTape^[k] s) = firstFrame s := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hfit : (delimit (advance (firstFrame (writeTape^[k] s)))).length ≤
            (writeTape^[k] s).length := by
          rw [hlen, ih, horig, advance_end]
          simpa [horig] using hspace
        rw [Function.iterate_succ_apply', writeTape_read hfit, ih, horig, advance_end]
    rw [hfix, horig]
    simpa [activeEdges, demands, countState, bitEncode_eq_flatMap] using
      (frameGet_state (List.replicate n true) (List.replicate i true)
        (List.replicate j true) [] out).2.2.2.2
  | cons p ps ih =>
    have hij : i < j := by
      by_contra h
      have h' := hcursor.resolve_left h
      have he : remaining n i j = [] := by
        have h₁ : j - i = 0 := by omega
        have h₂ : n - (i + 1) = 0 := by omega
        simp [remaining, row, h₁, h₂]
      rw [he] at hps
      contradiction
    have hjn : j < n := by rcases hj with h | ⟨h, _⟩ <;> omega
    have hstep := remaining_step hij hjn
    let i' := if j ≤ i + 1 then i + 1 else i
    let j' := if j ≤ i + 1 then n - 1 else j - 1
    have hrem : remaining n i' j' = ps := by
      rw [hps, List.cons.injEq] at hstep
      rcases hstep with ⟨rfl, hstep⟩
      by_cases h : j ≤ i + 1 <;> simpa [i', j', h] using hstep.symm
    have hp : p = (i, j) := by rw [hps, List.cons.injEq] at hstep; exact hstep.1
    subst p
    let chunk := if f (i, j) then bitEncode (demands [toEdge n (i, j)]) else []
    let out' := out ++ chunk
    have hout : advance (firstFrame s) = countState n i' j' (ps.map f) out' := by
      rw [hread, List.map_cons, advance_countState]
    have hi' : i' ≤ i + 1 := by unfold i'; split <;> omega
    have hj' : j' < n := by unfold j'; split <;> omega
    have hcursor' : i' < j' ∨ j' = n - 1 := by
      by_cases h : j ≤ i + 1
      · exact Or.inr (ite_eq_left h)
      · exact Or.inl (by simp [i', j', h]; omega)
    have hchunk : chunk.length ≤ 64 * n + 60 := by
      unfold chunk
      split
      · exact emit_length hij hjn
      · simp
    have hgrow : (delimit (advance (firstFrame s))).length ≤
        (delimit (firstFrame s)).length + (136 * n + 130) := by
      rw [hout, hread, length_delimit, length_delimit, countState_length, countState_length]
      simp only [List.length_map, List.length_cons, out', List.length_append]
      omega
    have hfit : (delimit (advance (firstFrame s))).length ≤ s.length := by
      simp only [List.length_cons, Nat.mul_succ] at hspace
      omega
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      rw [Function.iterate_succ_apply]
      have hread' := writeTape_read hfit
      have hs' : (delimit (firstFrame (writeTape s))).length +
          (136 * n + 130) * ps.length ≤ (writeTape s).length := by
        simp only [hread', writeTape_length]
        simp only [List.length_cons, Nat.mul_succ] at hspace
        omega
      rw [ih i' j' fuel out' (writeTape s) hrem (Or.inl hj') hcursor'
        (hread'.trans hout) hs' (by simpa using hfuel)]
      have prepend (e : Edge) (es : List Edge) :
          bitEncode (demands (e :: es)) = bitEncode (demands [e]) ++ bitEncode (demands es) :=
        encode_demands_append [e] es
      cases h : f (i, j)
      · simp [activeEdges, h, out', chunk]
      · simpa only [activeEdges, out', chunk, h, ite_true, List.filter_cons, List.map_cons,
          List.append_assoc] using congrArg (out ++ ·)
            (prepend (toEdge n (i, j)) (activeEdges n f ps)).symm

private def graphN (x : Bits) := unaryField true (unaryField false x)
private def graphBits (x : Bits) := unaryField false (unaryField false x)
private def graphK (x : Bits) := unaryField true x

private theorem polyGraphN : IsPolyTime graphN := (polyUnaryField false).comp (polyUnaryField true)
private theorem polyGraphBits : IsPolyTime graphBits :=
  (polyUnaryField false).comp (polyUnaryField false)
private theorem polyGraphK : IsPolyTime graphK := polyUnaryField true

private noncomputable def paddingSize : Polynomial ℕ :=
  (Polynomial.C 136 * Polynomial.X + Polynomial.C 130) * Polynomial.X

private def padding (x : Bits) : Bits :=
  List.replicate ((136 * x.length + 130) * x.length) false

private def tape (x : Bits) : Bits :=
  delimit (state (graphN x) [] (graphN x).tail (graphBits x) []) ++ padding x

private theorem polyTape : IsPolyTime tape := by
  have pad : IsPolyTime padding := by
    convert polySize paddingSize using 2 with x
    simp [padding, paddingSize]
  apply polyPack _ pad
  exact polyPack polyGraphN (polyPack (polyConst [])
    (polyPack (polyGraphN.comp polyTail) (polyPack polyGraphBits (polyConst []))))

private theorem tape_emitted (k n : ℕ) (f : ℕ × ℕ → Bool) :
    emitted (tape (encodeKG k n ((pairs n).map f))) = bitEncode (demands (edges n f)) := by
  let bs := (pairs n).map f
  let x := encodeKG k n bs
  have ht : tape x = delimit (countState n 0 (n - 1) bs []) ++
      padding x := by
    simp [tape, graphN, graphBits, x, encodeKG, unaryField_eq, countState, List.tail_replicate]
  have hr : firstFrame (tape x) = countState n 0 (n - 1) bs [] := by rw [ht, firstFrame_delimit]
  have hs : (delimit (firstFrame (tape x))).length + (136 * n + 130) * (pairs n).length ≤
      (tape x).length := by
    rw [hr, ht, List.length_append]
    apply Nat.add_le_add_left
    have h : x.length = k + n + (pairs n).length + 2 := by
      simp [x, bs, encodeKG]
      omega
    simp only [padding, List.length_replicate]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hf : (pairs n).length ≤ (bitEncode (tape x)).length + 1 := by
    rw [length_bitEncode_bits, ht, List.length_append, length_delimit, countState_length]
    simp [bs]
    omega
  simpa [emitted, x, edges, activeEdges] using loop_correct n f (pairs n) 0 (n - 1) _
    [] (tape x) (remaining_start n) (by omega) (Or.inr rfl) hr hs hf

private def budgetBits (x : Bits) :=
  expand (fun b => if b then List.replicate 8 true else []) (graphBits x) ++ graphK x

private theorem polyBudgetBits : IsPolyTime budgetBits :=
  polyAppend (polyGraphBits.comp (polyExpand _)) polyGraphK

private def mapGraph (x : Bits) : Bits :=
  let n := (graphN x).length
  let bound := budgetBits x
  let limit := if bound.isEmpty then [true] else encodeNat bound.length
  let payload := delimit (emitted (tape x)) ++ limit
  if (graphK x).length ≤ n then delimit (encodeNat (n + n * n)) ++ payload else []

private theorem polyMapGraph : IsPolyTime mapGraph := by
  have hn := polyGraphN.comp polyBinaryCount
  have hs : IsPolyTime (fun x => encodeNat ((graphN x).length * (graphN x).length)) := by
    simpa only [Function.comp_apply, decode_encode] using polyEncodeMul hn hn
  have ha : IsPolyTime (fun x => encodeNat
      ((graphN x).length + (graphN x).length * (graphN x).length)) := by
    simpa only [Function.comp_apply, decode_encode] using polyEncodeAdd hn hs
  unfold mapGraph
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte ((polyPair polyGraphN polyGraphK).comp polyLengthLe)
    (polyPack ha (polyPack (polyTape.comp polyEmitted)
      (polyIte (polyBudgetBits.comp polyIsEmpty) (polyConst [true])
        (polyBudgetBits.comp polyBinaryCount)))) (polyConst [])

private theorem budgetBits_length (k n : ℕ) (f : ℕ × ℕ → Bool) :
    (budgetBits (encodeKG k n ((pairs n).map f))).length = 8 * (edges n f).length + k := by
  have count (ps : List (ℕ × ℕ)) :
      ((ps.map f).flatMap (fun b => if b then List.replicate 8 true else [])).length =
        8 * (ps.filter f).length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases h : f p <;>
        simp only [List.map_cons, List.flatMap_cons, List.filter_cons, h, Bool.false_eq_true,
          ↓reduceIte, List.length_append, List.length_replicate, List.length_nil,
          List.length_cons, ih, Nat.mul_succ] <;> omega
  simp only [budgetBits, graphBits, graphK, encodeKG, unaryField_eq, Bool.false_eq_true,
    ite_false, ite_true, expand_eq, List.length_append, List.length_replicate, count, edges,
    List.length_map]

private theorem mapGraph_eq (k n : ℕ) (f : ℕ × ℕ → Bool) :
    mapGraph (encodeKG k n ((pairs n).map f)) =
      if k ≤ n then bitEncode (instanceOf k n f) else [] := by
  let x := encodeKG k n ((pairs n).map f)
  have hn : (graphN x).length = n := by simp [graphN, x, encodeKG, unaryField_eq]
  have hk : (graphK x).length = k := by simp [graphK, x, encodeKG, unaryField_eq]
  have hb := budgetBits_length k n f
  change (budgetBits x).length = _ at hb
  change mapGraph x = _
  by_cases h : k ≤ n
  · simp only [mapGraph, hn, hk, ite_eq_left h, x, tape_emitted]
    change _ ++ (_ ++ _) = delimit (encodeNat (n + n * n)) ++
      (delimit (bitEncode (demands (edges n f))) ++ encodeNat (max 1 (8 * (edges n f).length + k)))
    rw [← hb]
    congr 2
    cases he : budgetBits x with
    | nil => rfl
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons]
      rw [max_eq_right (by omega)]
  · simp [mapGraph, hk, hn, h]

private theorem mapGraph_correct (k n : ℕ) (f : ℕ × ℕ → Bool) :
    shortestCommonSuperstringDec (mapGraph (encodeKG k n ((pairs n).map f))) =
      vertexCoverDec (encodeKG k n ((pairs n).map f)) := by
  rw [mapGraph_eq, Bool.eq_iff_iff]
  by_cases hk : k ≤ n
  · simpa [hk, shortestCommonSuperstringDec, instanceOf_wellFormed] using
      (instanceOf_correct hk f).symm
  · simp only [ite_eq_right hk]
    have hnone : shortestCommonSuperstringDec [] = false := rfl
    rw [hnone, vertexCoverDec, kgDec_encodeKG_eq_true]
    simp only [List.length_map, true_and, Bool.false_eq_true, false_iff]
    rintro ⟨s, rfl, _⟩
    exact hk (by simpa using Finset.card_le_univ s)

private theorem vertexCoverInput (x : Bits) :
    ∃ k n f, isToVc (flipKG (reduceClique x)) = encodeKG k n ((pairs n).map f) := by
  have transform (k n : ℕ) (f : ℕ × ℕ → Bool) :
      ∃ k' n' f', isToVc (flipKG (encodeKG k n ((pairs n).map f))) =
        encodeKG k' n' ((pairs n').map f') := by
    rw [flipKG, decodeKG_eq_some_iff.mpr rfl]
    simp only [List.map_map, isToVc, decodeKG_eq_some_iff.mpr rfl]
    by_cases h : k ≤ n
    · exact ⟨n - k, n, not ∘ f, ite_eq_left h⟩
    · exact ⟨1, 0, fun _ => false, ite_eq_right h⟩
  unfold reduceClique
  split
  · exact transform _ _ _
  · exact transform 1 0 (fun _ => false)

/-- **SAT reduces to SHORTEST COMMON SUPERSTRING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR9]; Gallant, Maier and Storer
(1980). -/
public theorem satDec_polyManyOneRed_shortestCommonSuperstring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shortestCommonSuperstringDec
    := by
  refine ⟨fun x => mapGraph (isToVc (flipKG (reduceClique x))),
    ((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc).comp polyMapGraph,
    fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  obtain ⟨k, n, f, h⟩ := vertexCoverInput x
  change vertexCoverDec (isToVc (flipKG (reduceClique x))) =
    shortestCommonSuperstringDec (mapGraph (isToVc (flipKG (reduceClique x))))
  rw [h, mapGraph_correct]

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring
