/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.EdgeDominatingSetHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MINIMUM STRING ATTRACTOR

EDGE DOMINATING SET asks whether some set of at most `K` edges of a graph touches every edge, where
two edges touch when they share an endpoint, so that every edge touches itself. SAT reduces to it
(`EdgeDominatingSet.satDec_polyManyOneRed_edgeDominatingSet`), and this module reduces it to MINIMUM
STRING ATTRACTOR. The construction is derived here.

Every edge `d` has three letters of its own: a separator `s_d`, a hub `h_d` and a label `l_d`. The
block of `d` is written in pairs of letters: first `s_d h_d`, then `h_d l_e` for every edge `e` that
touches `d`. The word is the concatenation of the blocks. If it has `N` pairs, then it has an
attractor of size at most `N + K` exactly when some set of at most `K` edges touches every edge:

* The edges are distinct, so no two letters are adjacent in the same order at two places of the
  word. A set of positions is therefore an attractor exactly when it contains at least one of any
  two adjacent positions and an occurrence of every letter.
* An attractor contains a position of every pair, so one of size at most `N + K` contains both
  positions of at most `K` pairs. If it contains a label in the block of `d`, then it contains both
  positions of the first pair of this block whose second position it contains. Otherwise, as it
  contains the only occurrence of `s_d`, it would contain neither the first position of that pair
  nor the position before it. Since it contains an occurrence of every label, the edges whose
  blocks have a pair with both positions in the attractor touch every edge.
* Conversely, for a set of edges that touches every edge, take all separators, the second position
  of every pair in the blocks of these edges, and the first position of every pair in the other
  blocks. This is one position for every pair, and the separators of the edges of the set.

The full reference for Kempa and Prezza (2018), cited below, is in the documentation of
`CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open EdgeDominatingSet (EdgeDominatingSetInstance EdgeDominatingSetFeasible edgeDominatingSetDec)

/-! ### Attractors and adjacent letters -/

section Marks

variable {T : List ℕ} {Γ : Finset ℕ}

-- Some occurrence of the letters at positions `i, ..., i + d` contains a position of `Γ`.
private theorem exists_occurrence (h : IsStringAttractor T Γ) {i d : ℕ} (hi : i + d < T.length) :
    ∃ j, (∃ x ∈ Γ, j ≤ x ∧ x ≤ j + d) ∧ ∀ t ≤ d, T[j + t]? = T[i + t]? := by
  obtain ⟨j, j', hj, hj', he, x, hx, h₁, h₂⟩ := h.2 i (i + d) (Nat.le_add_right i d) hi
  have hl := congrArg List.length he
  simp only [substring, List.length_take, List.length_drop] at hl
  refine ⟨j, ⟨x, hx, h₁, by omega⟩, fun t ht => ?_⟩
  have := congrArg (·[t]?) he
  simp only [substring, List.getElem?_take, List.getElem?_drop] at this
  rwa [ite_eq_left (by omega), ite_eq_left (by omega)] at this

private theorem letter_marked (h : IsStringAttractor T Γ) {i a : ℕ} (ha : T[i]? = some a) :
    ∃ x ∈ Γ, T[x]? = some a := by
  obtain ⟨j, ⟨x, hx, h₁, h₂⟩, ht⟩ :=
    exists_occurrence h (d := 0) (List.getElem?_eq_some_iff.mp ha).1
  obtain rfl : x = j := by omega
  exact ⟨x, hx, (ht 0 le_rfl).trans ha⟩

private theorem pair_marked (h : IsStringAttractor T Γ) {i a b : ℕ} (ha : T[i]? = some a)
    (hb : T[i + 1]? = some b) :
    ∃ x, (x ∈ Γ ∨ x + 1 ∈ Γ) ∧ T[x]? = some a ∧ T[x + 1]? = some b := by
  obtain ⟨j, ⟨x, hx, h₁, h₂⟩, ht⟩ :=
    exists_occurrence h (d := 1) (List.getElem?_eq_some_iff.mp hb).1
  refine ⟨j, ?_, (ht 0 (Nat.zero_le 1)).trans ha, (ht 1 le_rfl).trans hb⟩
  rcases (by omega : x = j ∨ x = j + 1) with rfl | rfl
  exacts [.inl hx, .inr hx]

-- One of any two adjacent positions and an occurrence of every letter are enough.
private theorem isStringAttractor_of_marks (h : ∀ x ∈ Γ, x < T.length)
    (letter : ∀ i a : ℕ, T[i]? = some a → ∃ x ∈ Γ, T[x]? = some a)
    (pair : ∀ i, i + 1 < T.length → i ∈ Γ ∨ i + 1 ∈ Γ) : IsStringAttractor T Γ := by
  refine ⟨h, fun i j hij hj => ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · obtain ⟨x, hx, he⟩ := letter i _ (List.getElem?_eq_getElem hj)
    refine ⟨x, x, le_rfl, h x hx, ?_, x, hx, le_rfl, le_rfl⟩
    simp only [substring, Nat.add_sub_cancel_left, List.take_one, List.head?_drop, he,
      List.getElem?_eq_getElem hj]
  · rcases pair i (by omega) with hi | hi
    · exact ⟨i, j, hij, hj, rfl, i, hi, le_rfl, hij⟩
    · exact ⟨i, j, hij, hj, rfl, i + 1, hi, by omega, hlt⟩

end Marks

/-! ### Words written in pairs of letters -/

-- The letters at positions `2 * k` and `2 * k + 1` are those of the pair at index `k`.
private def spell (P : List (ℕ × ℕ)) : List ℕ := P.flatMap fun p => [p.1, p.2]

private theorem spell_getElem? (P : List (ℕ × ℕ)) (k : ℕ) :
    (spell P)[2 * k]? = P[k]?.map Prod.fst ∧ (spell P)[2 * k + 1]? = P[k]?.map Prod.snd := by
  induction P generalizing k with
  | nil => exact ⟨rfl, rfl⟩
  | cons p P ih =>
    rcases k with _ | k
    exacts [⟨rfl, rfl⟩, ih k]

section Pairs

variable {P : List (ℕ × ℕ)}

private theorem spell_fst {k : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p) :
    (spell P)[2 * k]? = some p.1 := by
  rw [(spell_getElem? P k).1, hk, Option.map_some]

private theorem spell_snd {k : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p) :
    (spell P)[2 * k + 1]? = some p.2 := by
  rw [(spell_getElem? P k).2, hk, Option.map_some]

private theorem read_spell {x a : ℕ} (h : (spell P)[x]? = some a) :
    ∃ k p, P[k]? = some p ∧ (x = 2 * k ∧ p.1 = a ∨ x = 2 * k + 1 ∧ p.2 = a) := by
  obtain ⟨k, rfl | rfl⟩ := x.even_or_odd'
  · rw [(spell_getElem? P k).1] at h
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k, p, hp, .inl ⟨rfl, he⟩⟩
  · rw [(spell_getElem? P k).2] at h
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k, p, hp, .inr ⟨rfl, he⟩⟩

-- The properties of the pairs of the reduction that the correctness proof uses. The remainder of a
-- letter modulo `3` is `0` for a separator, `1` for a hub and `2` for a label, and the quotient by
-- `3` is the number of its edge. So `p.1 / 3` is the number of the edge whose block contains `p`.
private structure Blocks (P : List (ℕ × ℕ)) : Prop where
  nodup : P.Nodup
  -- A pair consists of a separator and the hub of the same edge, or of a hub and a label.
  letters : ∀ p ∈ P, (p.1 % 3 = 0 ∧ p.2 = p.1 + 1) ∨ (p.1 % 3 = 1 ∧ p.2 % 3 = 2)
  -- Only the pair with the separator can be the first pair of a block.
  prev : ∀ k p, P[k]? = some p → p.1 % 3 = 1 →
    ∃ l q, k = l + 1 ∧ P[l]? = some q ∧ q.1 / 3 = p.1 / 3
  -- A block has a pair with the separator and a pair with a label.
  hub : ∀ p ∈ P, (p.1 % 3 = 0 → ∃ q ∈ P, q.1 = p.2) ∧ (p.1 % 3 = 1 → ∃ q ∈ P, q.2 = p.1)

private theorem Blocks.inj (hP : Blocks P) {k l : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p)
    (hl : P[l]? = some p) : k = l :=
  (hP.nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hk).1).mp (hk.trans hl.symm)

private theorem Blocks.type (hP : Blocks P) {k : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p) :
    (p.1 % 3 = 0 ∧ p.2 = p.1 + 1) ∨ (p.1 % 3 = 1 ∧ p.2 % 3 = 2) :=
  hP.letters p (List.mem_of_getElem? hk)

/-! ### From an attractor to a dominating set -/

section Attractor

variable {Γ : Finset ℕ}

-- A separator occurs only once.
private theorem Blocks.separator_mem (hP : Blocks P) (h : IsStringAttractor (spell P) Γ) {k : ℕ}
    {p : ℕ × ℕ} (hk : P[k]? = some p) (h0 : p.1 % 3 = 0) : 2 * k ∈ Γ := by
  obtain ⟨x, hx, he⟩ := letter_marked h (spell_fst hk)
  obtain ⟨l, q, hq, hl⟩ := read_spell he
  have := hP.type hk
  have := hP.type hq
  obtain ⟨rfl, e⟩ : x = 2 * l ∧ q.1 = p.1 := by omega
  obtain rfl : q = p := Prod.ext e (by omega)
  rwa [hP.inj hk hq]

-- The two letters of a pair are not adjacent anywhere else.
private theorem Blocks.pair_mem (hP : Blocks P) (h : IsStringAttractor (spell P) Γ) {k : ℕ}
    {p : ℕ × ℕ} (hk : P[k]? = some p) : 2 * k ∈ Γ ∨ 2 * k + 1 ∈ Γ := by
  obtain ⟨x, hx, h₁, h₂⟩ := pair_marked h (spell_fst hk) (spell_snd hk)
  obtain ⟨l, q, hq, hl⟩ := read_spell h₁
  obtain ⟨m, r, hr, hm⟩ := read_spell h₂
  have := hP.type hk
  have := hP.type hq
  have := hP.type hr
  obtain ⟨rfl, rfl⟩ : x = 2 * l ∧ m = l := by omega
  obtain rfl : r = q := Option.some.inj (hr.symm.trans hq)
  obtain rfl : r = p := Prod.ext (by omega) (by omega)
  rwa [hP.inj hk hq]

-- A hub at the start of a pair and the letter before it are not adjacent anywhere else.
private theorem Blocks.link_mem (hP : Blocks P) (h : IsStringAttractor (spell P) Γ) {k : ℕ}
    {p q : ℕ × ℕ} (hk : P[k]? = some p) (hq : P[k + 1]? = some q) (h1 : q.1 % 3 = 1)
    (he : p.1 / 3 = q.1 / 3) : 2 * k + 1 ∈ Γ ∨ 2 * (k + 1) ∈ Γ := by
  obtain ⟨x, hx, h₁, h₂⟩ := pair_marked h (spell_snd hk) (spell_fst hq)
  obtain ⟨l, r, hr, hl⟩ := read_spell h₁
  obtain ⟨m, s, hs, hm⟩ := read_spell h₂
  have := hP.type hk
  have := hP.type hr
  have := hP.type hs
  obtain ⟨rfl, e₁, rfl, e₂⟩ : x = 2 * l + 1 ∧ r.2 = p.2 ∧ m = l + 1 ∧ s.1 = q.1 := by
    rcases hl with ⟨rfl, e⟩ | hl
    · obtain rfl : m = l := by omega
      obtain rfl : r = s := Option.some.inj (hr.symm.trans hs)
      omega
    · omega
  obtain ⟨l', r', hl', hr', e₃⟩ := hP.prev _ s hs (by omega)
  obtain rfl : l' = l := by omega
  obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
  obtain rfl : r = p := Prod.ext (by omega) e₁
  rwa [hP.inj hk hr]

-- If the second position of a pair is in `Γ`, then so are both positions of some pair of its block:
-- of the pair itself, or else of an earlier pair, because the position before the pair is in `Γ`.
private theorem Blocks.exists_both_mem (hP : Blocks P) (h : IsStringAttractor (spell P) Γ) (k : ℕ)
    (p : ℕ × ℕ) (hk : P[k]? = some p) (hm : 2 * k + 1 ∈ Γ) :
    ∃ l q, P[l]? = some q ∧ 2 * l ∈ Γ ∧ 2 * l + 1 ∈ Γ ∧ q.1 / 3 = p.1 / 3 := by
  induction k using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    by_cases h2 : 2 * k ∈ Γ
    · exact ⟨k, p, hk, h2, hm, rfl⟩
    have h1 : p.1 % 3 = 1 := by
      rcases hP.type hk with ⟨h0, -⟩ | ⟨h1, -⟩
      exacts [absurd (hP.separator_mem h hk h0) h2, h1]
    obtain ⟨l, q, rfl, hq, he⟩ := hP.prev k p hk h1
    obtain ⟨m, r, hr, h₁, h₂, he'⟩ :=
      ih l l.lt_succ_self q hq ((hP.link_mem h hq hk h1 he).resolve_right h2)
    exact ⟨m, r, hr, h₁, h₂, he'.trans he⟩

-- An attractor with at most `K` positions more than there are pairs gives a set `C` of at most `K`
-- edge numbers such that every label occurs in the block of an edge with its number in `C`.
private theorem exists_dominating (hP : Blocks P) (h : IsStringAttractor (spell P) Γ) {K : ℕ}
    (hK : Γ.card ≤ P.length + K) :
    ∃ C : Finset ℕ, C.card ≤ K ∧ ∀ p ∈ P, p.2 % 3 = 2 → ∃ q ∈ P, q.2 = p.2 ∧ q.1 / 3 ∈ C := by
  let A := (Finset.range P.length).filter (2 * · ∈ Γ)
  let B := (Finset.range P.length).filter (2 * · + 1 ∈ Γ)
  have hAB : (A ∪ B).card = P.length := by
    rw [← Finset.filter_or, Finset.filter_true_of_mem, Finset.card_range]
    exact fun k hk => hP.pair_mem h (List.getElem?_eq_getElem (Finset.mem_range.mp hk))
  have hle : A.card + B.card ≤ Γ.card := by
    rw [← Finset.card_image_of_injective A (f := (2 * ·)) (fun a b => by simp),
      ← Finset.card_image_of_injective B (f := (2 * · + 1)) (fun a b => by simp),
      ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_) <;> intro x hx <;>
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx <;> exact (Finset.mem_filter.mp hk).2
    · refine Finset.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l, -, he⟩ := Finset.mem_image.mp hy
      omega
  have hinter := Finset.card_union_add_card_inter A B
  refine ⟨(A ∩ B).image fun k => (P[k]?.getD (0, 0)).1 / 3, Finset.card_image_le.trans (by omega),
    fun p hp h2 => ?_⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨x, hx, he⟩ := letter_marked h (spell_snd hk)
  obtain ⟨l, q, hq, hl⟩ := read_spell he
  have := hP.type hq
  obtain ⟨rfl, e⟩ : x = 2 * l + 1 ∧ q.2 = p.2 := by omega
  obtain ⟨m, r, hr, h₁, h₂, he'⟩ := hP.exists_both_mem h l q hq hx
  have hm := (List.getElem?_eq_some_iff.mp hr).1
  exact ⟨q, List.mem_of_getElem? hq, e, Finset.mem_image.mpr
    ⟨m, by simp [A, B, hm, h₁, h₂], by simp [hr, he']⟩⟩

end Attractor

/-! ### From a dominating set to an attractor -/

-- Conversely, such a set `C` gives an attractor with at most `C.card` positions more than pairs.
private theorem exists_attractor (hP : Blocks P) {C : Finset ℕ}
    (hC : ∀ p ∈ P, p.2 % 3 = 2 → ∃ q ∈ P, q.2 = p.2 ∧ q.1 / 3 ∈ C) :
    ∃ Γ, IsStringAttractor (spell P) Γ ∧ Γ.card ≤ P.length + C.card := by
  -- One position of every pair, and the separators of the edges in `C`.
  let f (k : ℕ) : ℕ := (P[k]?.getD (0, 0)).1
  let S := (Finset.range P.length).filter fun k => f k % 3 = 0 ∧ f k / 3 ∈ C
  let Γ := (Finset.range P.length).image (fun k => if f k / 3 ∈ C then 2 * k + 1 else 2 * k) ∪
    S.image (2 * ·)
  have hf {k : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p) : f k = p.1 := by simp [f, hk]
  have mem {k : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p) : k ∈ Finset.range P.length :=
    Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hk).1
  have get {k : ℕ} (hk : k ∈ Finset.range P.length) : ∃ p, P[k]? = some p :=
    ⟨_, List.getElem?_eq_getElem (Finset.mem_range.mp hk)⟩
  have odd {k : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p) (h : p.1 / 3 ∈ C) : 2 * k + 1 ∈ Γ :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, mem hk, by simp [hf hk, h]⟩)
  have even {k : ℕ} {p : ℕ × ℕ} (hk : P[k]? = some p) (h : p.1 % 3 = 0 ∨ p.1 / 3 ∉ C) :
      2 * k ∈ Γ := by
    by_cases hp : p.1 / 3 ∈ C
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨mem hk, by rw [hf hk]; exact ⟨h.resolve_right (not_not.mpr hp), hp⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, mem hk, by simp [hf hk, hp]⟩)
  refine ⟨Γ, isStringAttractor_of_marks ?_ ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl | rfl⟩ : ∃ k ∈ Finset.range P.length, x = 2 * k ∨ x = 2 * k + 1 := by
      rcases Finset.mem_union.mp hx with hx | hx <;> obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      · exact ⟨k, hk, by split_ifs <;> simp⟩
      · exact ⟨k, (Finset.mem_filter.mp hk).1, .inl rfl⟩
    all_goals obtain ⟨p, hp⟩ := get hk
    · exact (List.getElem?_eq_some_iff.mp (spell_fst hp)).1
    · exact (List.getElem?_eq_some_iff.mp (spell_snd hp)).1
  · intro i a ha
    obtain ⟨k, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := read_spell ha <;> have ht := hP.type hp
    · by_cases h0 : p.1 % 3 = 0 ∨ p.1 / 3 ∉ C
      · exact ⟨2 * k, even hp h0, ha⟩
      push Not at h0
      obtain ⟨q, hq, e⟩ := (hP.hub p (List.mem_of_getElem? hp)).2 (by omega)
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hq
      have := hP.type hl
      refine ⟨2 * l + 1, odd hl ?_, e ▸ spell_snd hl⟩
      rw [show q.1 / 3 = p.1 / 3 by omega]
      exact h0.2
    · by_cases h0 : p.1 / 3 ∈ C
      · exact ⟨2 * k + 1, odd hp h0, ha⟩
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨q, hq, e⟩ := (hP.hub p (List.mem_of_getElem? hp)).1 h1
        obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hq
        refine ⟨2 * l, even hl (.inr ?_), e ▸ spell_fst hl⟩
        rwa [show q.1 / 3 = p.1 / 3 by omega]
      · obtain ⟨q, hq, e, hm⟩ := hC p (List.mem_of_getElem? hp) h2
        obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hq
        exact ⟨2 * l + 1, odd hl hm, e ▸ spell_snd hl⟩
  · intro i hi
    obtain ⟨k, p, hp, hk⟩ := read_spell (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi))
    obtain ⟨l, q, hq, hl⟩ := read_spell (List.getElem?_eq_getElem hi)
    by_cases h0 : p.1 / 3 ∈ C <;> rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inr (odd hp h0)
    · exact .inl (odd hp h0)
    · exact .inl (even hp (.inr h0))
    · obtain rfl : l = k + 1 := by omega
      refine .inr (even hq ?_)
      by_contra! h1
      have := hP.type hq
      obtain ⟨m, r, hm, hr, e⟩ := hP.prev _ q hq (by omega)
      obtain rfl : k = m := by omega
      obtain rfl := Option.some.inj (hp.symm.trans hr)
      exact h0 (e ▸ h1.2)
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (Finset.card_range _).le) (Finset.card_image_le.trans ?_))
    refine Finset.card_le_card_of_injOn (fun k => f k / 3)
      (fun k hk => (Finset.mem_filter.mp hk).2.2) fun k hk l hl he => ?_
    obtain ⟨hk, a, -⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl, b, -⟩ := Finset.mem_filter.mp hl
    obtain ⟨p, hp⟩ := get hk
    obtain ⟨q, hq⟩ := get hl
    dsimp only at he
    rw [hf hp] at a he
    rw [hf hq] at b he
    have := hP.type hp
    have := hP.type hq
    obtain rfl : p = q := Prod.ext (by omega) (by omega)
    exact hP.inj hp hq

end Pairs

/-! ### The word of an edge list -/

-- The number of the edge `d`, whose separator, hub and label are the letters `3 * code d`,
-- `3 * code d + 1` and `3 * code d + 2`.
private def code (d : ℕ × ℕ) : ℕ := Nat.pair d.1 d.2

private theorem code_inj {d e : ℕ × ℕ} (h : code d = code e) : d = e :=
  Prod.ext_iff.mpr (Nat.pair_eq_pair.mp h)

-- Whether `d` and `e` share an endpoint.
private def touch (d e : ℕ × ℕ) : Bool :=
  decide (d.1 = e.1) || decide (d.1 = e.2) || decide (d.2 = e.1) || decide (d.2 = e.2)

private theorem touch_iff {d e : ℕ × ℕ} :
    touch d e = true ↔ d.1 = e.1 ∨ d.1 = e.2 ∨ d.2 = e.1 ∨ d.2 = e.2 := by
  simp [touch, or_assoc]

-- The block of `d`, as a list of pairs of letters.
private def block (es : List (ℕ × ℕ)) (d : ℕ × ℕ) : List (ℕ × ℕ) :=
  (3 * code d, 3 * code d + 1) ::
    es.flatMap fun e => if touch d e then [(3 * code d + 1, 3 * code e + 2)] else []

-- The pairs of letters of the word of the reduction, which is `spell (pairsOf es)`.
private def pairsOf (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.flatMap (block es)

private theorem mem_block {es : List (ℕ × ℕ)} {d p : ℕ × ℕ} :
    p ∈ block es d ↔ p = (3 * code d, 3 * code d + 1) ∨
      ∃ e ∈ es, touch d e = true ∧ p = (3 * code d + 1, 3 * code e + 2) := by
  simp only [block, List.mem_cons, List.mem_flatMap]
  refine or_congr_right (exists_congr fun e => and_congr_right fun _ => ?_)
  split <;> simp_all

private theorem mem_pairsOf {es : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ pairsOf es ↔ ∃ d ∈ es, p = (3 * code d, 3 * code d + 1) ∨
      ∃ e ∈ es, touch d e = true ∧ p = (3 * code d + 1, 3 * code e + 2) := by
  simp only [pairsOf, List.mem_flatMap, mem_block]

private theorem fst_of_mem_block {es : List (ℕ × ℕ)} {d p : ℕ × ℕ} (h : p ∈ block es d) :
    p.1 / 3 = code d := by
  rcases mem_block.mp h with rfl | ⟨e, -, -, rfl⟩ <;> dsimp only <;> omega

private theorem nodup_pairsOf {es : List (ℕ × ℕ)} (h : es.Nodup) : (pairsOf es).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun d _ => List.nodup_cons.mpr ⟨?_, List.nodup_flatMap.mpr
    ⟨fun e _ => ?_, h.imp fun {e e'} hne p hp hp' => ?_⟩⟩, h.imp fun {d d'} hne p hp hp' =>
      hne (code_inj ((fst_of_mem_block hp).symm.trans (fst_of_mem_block hp')))⟩
  · simp only [List.mem_flatMap, not_exists, not_and]
    intro e _
    split <;> simp
  · split <;> simp
  · dsimp only at hp hp'
    split at hp <;> split at hp' <;> simp only [List.mem_singleton, List.not_mem_nil] at hp hp'
    have := congrArg Prod.snd (hp.symm.trans hp')
    exact hne (code_inj (by omega))

-- In the blocks of a list `l` of edges, a pair starting with a hub follows a pair of its block.
private theorem prev_flatMap (es l : List (ℕ × ℕ)) (k : ℕ) (p : ℕ × ℕ)
    (hk : (l.flatMap (block es))[k]? = some p) (h1 : p.1 % 3 = 1) :
    ∃ m q, k = m + 1 ∧ (l.flatMap (block es))[m]? = some q ∧ q.1 / 3 = p.1 / 3 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons d l ih =>
    rw [List.flatMap_cons] at hk ⊢
    rcases lt_or_ge k (block es d).length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hk
      cases k with
      | zero =>
        obtain rfl := Option.some.inj hk
        omega
      | succ m =>
        have hm : m < (block es d).length := by omega
        exact ⟨m, (block es d)[m], rfl,
          by rw [List.getElem?_append_left hm, List.getElem?_eq_getElem hm],
          (fst_of_mem_block (List.getElem_mem hm)).trans
            (fst_of_mem_block (List.mem_of_getElem? hk)).symm⟩
    · rw [List.getElem?_append_right hge] at hk
      obtain ⟨m, q, hm, hq, he⟩ := ih _ hk
      refine ⟨(block es d).length + m, q, by omega, ?_, he⟩
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem blocks_pairsOf {es : List (ℕ × ℕ)} (h : es.Nodup) : Blocks (pairsOf es) := by
  refine ⟨nodup_pairsOf h, fun p hp => ?_, prev_flatMap es es, fun p hp => ?_⟩ <;>
    obtain ⟨d, hd, rfl | ⟨e, he, ht, rfl⟩⟩ := mem_pairsOf.mp hp
  · dsimp only
    omega
  · dsimp only
    omega
  · exact ⟨fun _ => ⟨_, mem_pairsOf.mpr
      ⟨d, hd, .inr ⟨d, hd, touch_iff.mpr (.inl rfl), rfl⟩⟩, rfl⟩, fun h1 => by omega⟩
  · exact ⟨fun h1 => by omega, fun _ => ⟨_, mem_pairsOf.mpr ⟨d, hd, .inl rfl⟩, rfl⟩⟩

private theorem feasible_iff {n K : ℕ} {es : List (ℕ × ℕ)} (h : es.Nodup) :
    EdgeDominatingSetFeasible (n, es, K) ↔
      MinimumStringAttractorFeasible (spell (pairsOf es), (pairsOf es).length + K) := by
  constructor
  · rintro ⟨D, hs, hK, hD⟩
    obtain ⟨Γ, hΓ, hc⟩ := exists_attractor (blocks_pairsOf h) (C := (D.map code).toFinset)
      fun p hp h2 => by
        obtain ⟨d, hd, rfl | ⟨e, he, ht, rfl⟩⟩ := mem_pairsOf.mp hp
        · omega
        obtain ⟨c, hc, hce⟩ := hD e he
        refine ⟨(3 * code c + 1, 3 * code e + 2),
          mem_pairsOf.mpr ⟨c, hs.subset hc, .inr ⟨e, he, touch_iff.mpr hce, rfl⟩⟩, rfl, ?_⟩
        rw [List.mem_toFinset, show (3 * code c + 1) / 3 = code c by omega]
        exact List.mem_map_of_mem hc
    exact ⟨Γ, hΓ, hc.trans (Nat.add_le_add_left
      ((List.toFinset_card_le _).trans ((List.length_map code).trans_le hK)) _)⟩
  · rintro ⟨Γ, hΓ, hc⟩
    obtain ⟨C, hC, hdom⟩ := exists_dominating (blocks_pairsOf h) hΓ hc
    refine ⟨es.filter fun e => decide (code e ∈ C), List.filter_sublist, ?_, fun e he => ?_⟩
    · rw [← List.length_map code, ← List.toFinset_card_of_nodup
        ((h.filter _).map fun _ _ => code_inj)]
      refine (Finset.card_le_card fun c hc => ?_).trans hC
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      exact of_decide_eq_true (List.mem_filter.mp he).2
    · obtain ⟨q, hq, h2, hm⟩ := hdom _ (mem_pairsOf.mpr
        ⟨e, he, .inr ⟨e, he, touch_iff.mpr (.inl rfl), rfl⟩⟩) (by dsimp only; omega)
      obtain ⟨d, hd, rfl | ⟨e', he', ht, rfl⟩⟩ := mem_pairsOf.mp hq <;> dsimp only at h2 hm
      · omega
      · obtain rfl : e' = e := code_inj (by omega)
        rw [show (3 * code d + 1) / 3 = code d by omega] at hm
        exact ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hm⟩, touch_iff.mp ht⟩

/-! ### The reduction -/

-- The entries `a.1` and `b.1` of the edge list, at positions `a.2` and `b.2`, that together violate
-- `EdgeDominatingSet.WellFormed`.
private def faults (i : EdgeDominatingSetInstance) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  i.2.1.zipIdx.flatMap fun a => i.2.1.zipIdx.flatMap fun b =>
    if decide (a.1.1 < i.1) && decide (a.1.2 < i.1) && !decide (a.1.1 = a.1.2) &&
      !(decide (b.1.1 = a.1.2) && decide (b.1.2 = a.1.1)) &&
      (!(decide (a.1.1 = b.1.1) && decide (a.1.2 = b.1.2)) || decide (a.2 = b.2)) then []
    else [(a.1, b.1)]

private theorem faults_eq_nil_iff {i : EdgeDominatingSetInstance} :
    faults i = [] ↔ EdgeDominatingSet.WellFormed i := by
  obtain ⟨n, es, K⟩ := i
  simp only [faults, List.flatMap_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, not_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, Prod.forall, List.mem_zipIdx_iff_getElem?,
    EdgeDominatingSet.WellFormed]
  constructor
  · intro h
    refine ⟨List.nodup_iff_getElem?_ne_getElem?.mpr fun j k hjk hk he => ?_, fun a b hab => ?_⟩
    · have hk' := List.getElem?_eq_getElem hk
      have := h _ _ _ (he.trans hk') _ _ _ hk'
      omega
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hab
      have := h _ _ _ hj _ _ _ hj
      refine ⟨by omega, by omega, by omega, fun hba => ?_⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hba
      have := h _ _ _ hj _ _ _ hk
      omega
  · rintro ⟨hn, hw⟩ a b j hj c d k hk
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hw a b (List.mem_of_getElem? hj)
    refine ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ?_⟩, ?_⟩
    · by_contra! h
      obtain ⟨rfl, rfl⟩ := h
      exact h₄ (List.mem_of_getElem? hk)
    · by_contra! h
      obtain ⟨⟨rfl, rfl⟩, hjk⟩ := h
      exact hjk ((hn.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1).mp (hj.trans hk.symm))

-- Malformed instances go to a one-letter word with budget zero, which is a no-instance.
private def convert (i : EdgeDominatingSetInstance) : MinimumStringAttractorInstance :=
  if decide ((faults i).length = 0) then
    (spell (pairsOf i.2.1), (pairsOf i.2.1).length + i.2.2)
  else ([0], 0)

private theorem not_feasible : ¬ MinimumStringAttractorFeasible ([0], 0) := by
  rintro ⟨Γ, hΓ, hc⟩
  obtain ⟨x, hx, -⟩ := letter_marked hΓ (i := 0) rfl
  exact Nat.not_lt_of_ge hc (Finset.card_pos.mpr ⟨x, hx⟩)

private theorem convert_iff (i : EdgeDominatingSetInstance) :
    MinimumStringAttractorFeasible (convert i) ↔
      EdgeDominatingSet.WellFormed i ∧ EdgeDominatingSetFeasible i := by
  by_cases h : EdgeDominatingSet.WellFormed i
  · rw [convert, ite_eq_left (by simp [faults_eq_nil_iff.mpr h]), and_iff_right h]
    exact (feasible_iff h.1).symm
  · rw [convert, ite_eq_right (by simp [faults_eq_nil_iff, h])]
    exact iff_of_false not_feasible fun h' => h h'.1

/-! ### Polynomial time -/

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem polyCode {f : α → ℕ × ℕ} (hf : PolyRaw f) : PolyRaw fun a => 3 * code (f a) := by
  have h₁ := hf.comp PolyRaw.fst
  have h₂ := hf.comp PolyRaw.snd
  exact .natMul (.const 3) ((polyLt h₁ h₂).ite (.natAdd (.natMul h₂ h₂) h₁)
    (.natAdd (.natAdd (.natMul h₁ h₁) h₁) h₂) |>.congr fun a => by simp [code, Nat.pair])

private theorem polyTouch {f g : α → ℕ × ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => touch (f a) (g a) := by
  have f₁ := hf.comp PolyRaw.fst
  have f₂ := hf.comp PolyRaw.snd
  have g₁ := hg.comp PolyRaw.fst
  have g₂ := hg.comp PolyRaw.snd
  exact .boolOp or (.boolOp or (.boolOp or (polyEq f₁ g₁) (polyEq f₁ g₂)) (polyEq f₂ g₁))
    (polyEq f₂ g₂)

end Poly

private theorem polyPairsOf : PolyRaw pairsOf := by
  have hd : PolyRaw fun q : List (ℕ × ℕ) × (ℕ × ℕ) => q.2 := .snd
  have h₁ : PolyRaw fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2 := PolyRaw.fst.comp .snd
  have h₂ : PolyRaw fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2 := .snd
  exact PolyRaw.listFlatMap (h := fun es : List (ℕ × ℕ) => es) (f := block) .id
    (((polyCode hd).pair ((polyCode hd).comp .succ)).cons (.listFlatMap .fst
      ((polyTouch h₁ h₂).ite (((polyCode h₁).comp .succ).pair
        (((polyCode h₂).comp .succ).comp .succ)).singleton .nil)))

private theorem polySpell : PolyRaw spell :=
  PolyRaw.listFlatMap (h := fun P : List (ℕ × ℕ) => P) (f := fun _ p => [p.1, p.2]) .id
    ((PolyRaw.snd.comp .fst).cons (PolyRaw.snd.comp .snd).singleton)

private theorem polyFaults : PolyRaw faults := by
  let Q := (EdgeDominatingSetInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)
  have hl : PolyRaw fun i : EdgeDominatingSetInstance => i.2.1.zipIdx :=
    (PolyRaw.snd.comp .fst).comp .zipIdx
  have hn : PolyRaw fun q : Q => q.1.1.1 := (PolyRaw.fst.comp .fst).comp .fst
  have ha : PolyRaw fun q : Q => q.1.2 := PolyRaw.fst.comp .snd
  have hb : PolyRaw fun q : Q => q.2 := .snd
  have a₁ := (ha.comp .fst).comp .fst
  have a₂ := (ha.comp .fst).comp .snd
  have b₁ := (hb.comp .fst).comp .fst
  have b₂ := (hb.comp .fst).comp .snd
  have test := PolyRaw.boolOp and (.boolOp (fun x y => x && !y)
    (.boolOp (fun x y => x && !y) (.boolOp and (polyLt a₁ hn) (polyLt a₂ hn)) (polyEq a₁ a₂))
    (.boolOp and (polyEq b₁ a₂) (polyEq b₂ a₁))) (.boolOp (fun x y => !x || y)
      (.boolOp and (polyEq a₁ b₁) (polyEq a₂ b₂)) (polyEq (ha.comp .snd) (hb.comp .snd)))
  exact .listFlatMap hl (.listFlatMap (PolyRaw.fst.comp hl)
    (test.ite .nil ((ha.comp .fst).pair (hb.comp .fst)).singleton))

private theorem polyConvert : PolyRaw convert := by
  have hP : PolyRaw fun i : EdgeDominatingSetInstance => pairsOf i.2.1 :=
    (PolyRaw.snd.comp .fst).comp polyPairsOf
  exact (polyEq (polyFaults.comp .length) (.const 0)).ite ((hP.comp polySpell).pair
    (.natAdd (hP.comp .length) (PolyRaw.snd.comp .snd))) (.const _)

private theorem edgeDominatingSetDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed edgeDominatingSetDec minimumStringAttractorDec := by
  have hc : PolyCanonical EdgeDominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd : PolyDecodable EdgeDominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  refine ⟨_, (PolyRaw.decodeElim hc hd polyConvert ([0], 0)).comp
    KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [Function.comp_apply, edgeDominatingSetDec, minimumStringAttractorDec,
    bitDecode_bitEncode]
  cases bitDecode (α := EdgeDominatingSetInstance) x with
  | none => simp [not_feasible]
  | some i => exact decide_eq_decide.mpr (convert_iff i).symm

/-- **SAT reduces to MINIMUM STRING ATTRACTOR.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Kempa and Prezza (2018), Theorem 4.2 with `k = n`. -/
public theorem satDec_polyManyOneRed_minimumStringAttractor :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumStringAttractorDec :=
  EdgeDominatingSet.satDec_polyManyOneRed_edgeDominatingSet.trans
    edgeDominatingSetDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
