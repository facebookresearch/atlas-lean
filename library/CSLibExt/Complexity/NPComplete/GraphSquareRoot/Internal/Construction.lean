/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphSquareRootDefs
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import Mathlib.Tactic.IntervalCases

/-!
# Combinatorial 3-COLOR to GRAPH SQUARE ROOT construction

This internal module defines the target graph `target n es` (assembled from 23 structured edge
buckets), proves its well-formedness (`wellFormed_target`), and proves the equivalence between
3-colorability of `(n, es)` and existence of a graph square root (`feasible_target_iff`) using a
local tail lemma (`tail_lemma`).

## Sources and adaptation

The 3-COLOR to SET SPLITTING to GRAPH SQUARE ROOT construction in this module is derived here by
adapting the tail gadget of Motwani and Sudan and the set-splitting construction of Farzad, Lau,
Le and Tuy (without the three extra vertices `X`, `S'₁`, `S'₂` that Farzad, Lau, Le and Tuy add
to enforce girth four in the square root, since GRAPH SQUARE ROOT imposes no girth bound):

- Tail lemma (`tail_lemma`): adapted from R. Motwani and M. Sudan, "Computing Roots of Graphs is
  Hard", 1994 author manuscript (`https://people.csail.mit.edu/madhu/papers/1994/square.pdf`),
  Section 4.2, Lemma 4, pp. 6-7 (journal version: *Discrete Applied Mathematics* 54 (1994),
  81-88, doi:10.1016/0166-218X(94)00023-9 (not read; unverified)); also restated as Lemma 4.1 on
  p. 405 of Farzad, Lau, Le and Tuy below. Motwani and Sudan assume global connectivity of `G` in
  the proof of Lemma 4 to deduce that `c` has a neighbor outside `{a, b, c, d}` (p. 6); here
  `tail_lemma` replaces global connectivity by the explicit local outside-neighbor hypothesis
  `hcOut : ∃ u, G.Adj c u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d`, and states both the inclusion of
  `H`-neighbors of `d` and the equivalence `H.Adj d x ↔ G.Adj c x` outside `{a, b, c, d}`.
- Set-splitting construction: adapted from B. Farzad, L. C. Lau, V. B. Le and N. N. Tuy,
  "Computing Graph Roots Without Short Cycles", STACS 2009 / arXiv:0902.2150
  (`https://arxiv.org/abs/0902.2150`), Section 4, Lemma 4.1 and Lemmas 4.2-4.3, printed pp.
  405-406 (which notes on p. 406 that dropping the three girth-four vertices `X`, `S'₁`, `S'₂`
  recovers the earlier chordal-root construction of Lau and Corneil, cited there as [16, §3.1.1]
  (not read; unverified)). Here two non-adjacent partition vertices `0, 1` play the role of
  `S₁, S₂` without `X`, `S'₁`, `S'₂`, and the set-splitting instance encodes 3-COLOR directly.
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot.Internal

open Cslib.Complexity.Karp

/- ### Part 1: Tail lemma and combinatorial reduction from 3-COLOR -/

/- Local outside-neighbor form of the tail lemma (adapted from R. Motwani and M. Sudan,
"Computing Roots of Graphs is Hard", 1994 author manuscript, Section 4.2, Lemma 4, pp. 6-7, and
Farzad, Lau, Le and Tuy, arXiv:0902.2150, Section 4, Lemma 4.1, p. 405): instead of assuming
global connectivity of `G` as in Motwani and Sudan's proof (p. 6), we assume directly that `c`
has at least one neighbor outside `{a, b, c, d}` in `G` (`hcOut`), and conclude both that every
`H`-neighbor of `d` is either `c` or a `G`-neighbor of `c` outside `{a, b, c, d}`, and that for
every `x ∉ {a, b, c, d}`, `H.Adj d x ↔ G.Adj c x`. -/
private theorem tail_lemma {V : Type*} {G H : SimpleGraph V} (hsq : H.square = G)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (haG : ∀ x, G.Adj a x ↔ x = b ∨ x = c)
    (hbG : ∀ x, G.Adj b x ↔ x = a ∨ x = c ∨ x = d)
    (hcOut : ∃ u, G.Adj c u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d) :
    (∀ w, H.Adj d w → w = c ∨ (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ G.Adj c w)) ∧
    (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → (H.Adj d x ↔ G.Adj c x)) := by
  have hHG : ∀ u v, H.Adj u v → G.Adj u v := fun u v h => by
    rw [← hsq]; exact ⟨H.ne_of_adj h, Or.inl h⟩
  have hsq_iff : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (H.Adj u v ∨ ∃ w, H.Adj u w ∧ H.Adj w v) := by
    intro u v; rw [← hsq]; exact SimpleGraph.square_adj H u v
  have hnac : ¬ H.Adj a c := by
    intro hacH
    have hc_sub : ∀ w, H.Adj c w → w = a ∨ w = b := by
      intro w hcw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · have haw : G.Adj a w := (hsq_iff a w).2 ⟨Ne.symm hwa, Or.inr ⟨c, hacH, hcw⟩⟩
        rcases (haG w).1 haw with rfl | rfl
        · exact Or.inr rfl
        · exact absurd hcw (H.loopless.1 _)
    obtain ⟨u, hcuG, hua, hub, huc, hud⟩ := hcOut
    obtain ⟨-, hcuH | ⟨w, hcw, hwu⟩⟩ := (hsq_iff c u).1 hcuG
    · rcases hc_sub u hcuH with rfl | rfl <;> contradiction
    · rcases hc_sub w hcw with hwa | hwb
      · subst hwa; rcases (haG u).1 (hHG w u hwu) with rfl | rfl <;> contradiction
      · subst hwb; rcases (hbG u).1 (hHG w u hwu) with rfl | rfl | rfl <;> contradiction
  have haH : ∀ w, H.Adj a w ↔ w = b := by
    have habH : H.Adj a b := by
      have habG : G.Adj a b := (haG b).2 (Or.inl rfl)
      obtain ⟨-, h | ⟨w, haw, hwb⟩⟩ := (hsq_iff a b).1 habG
      · exact h
      · rcases (haG w).1 (hHG a w haw) with rfl | rfl
        · exact absurd hwb (H.loopless.1 _)
        · exact absurd haw hnac
    intro w
    constructor
    · intro haw
      rcases (haG w).1 (hHG a w haw) with rfl | rfl
      · rfl
      · exact absurd haw hnac
    · rintro rfl; exact habH
  have hbH : ∀ w, H.Adj b w ↔ w = a ∨ w = c := by
    have hbcH : H.Adj b c := by
      have hacG : G.Adj a c := (haG c).2 (Or.inr rfl)
      obtain ⟨-, h | ⟨w, haw, hwc⟩⟩ := (hsq_iff a c).1 hacG
      · exact absurd h hnac
      · rw [haH w] at haw; subst haw; exact hwc
    intro w
    constructor
    · intro hbw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · have hawG : G.Adj a w := (hsq_iff a w).2 ⟨Ne.symm hwa, Or.inr ⟨b, (haH b).2 rfl, hbw⟩⟩
        rcases (haG w).1 hawG with rfl | rfl
        · exact absurd hbw (H.loopless.1 _)
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ((haH b).2 rfl).symm
      · exact hbcH
  have hcH : ∀ w, H.Adj c w ↔ w = b ∨ w = d := by
    have hcdH : H.Adj c d := by
      have hbdG : G.Adj b d := (hbG d).2 (Or.inr (Or.inr rfl))
      obtain ⟨-, h | ⟨w, hbw, hwd⟩⟩ := (hsq_iff b d).1 hbdG
      · rcases (hbH d).1 h with rfl | rfl
        · exact absurd rfl had
        · exact absurd rfl hcd
      · rcases (hbH w).1 hbw with rfl | rfl
        · rcases (haH d).1 hwd with rfl; exact absurd rfl hbd
        · exact hwd
    intro w
    constructor
    · intro hcw
      by_cases hwb : w = b
      · exact Or.inl hwb
      · have hbwG : G.Adj b w := (hsq_iff b w).2 ⟨Ne.symm hwb, Or.inr ⟨c, (hbH c).2 (Or.inr rfl),
        hcw⟩⟩
        rcases (hbG w).1 hbwG with rfl | rfl | rfl
        · exact absurd hcw.symm hnac
        · exact absurd hcw (H.loopless.1 _)
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ((hbH c).2 (Or.inr rfl)).symm
      · exact hcdH
  have hmain : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → (H.Adj d x ↔ G.Adj c x) := by
    intro x hxa hxb hxc hxd
    rw [hsq_iff c x]
    constructor
    · intro hdx
      exact ⟨Ne.symm hxc, Or.inr ⟨d, (hcH d).2 (Or.inr rfl), hdx⟩⟩
    · rintro ⟨-, hcx | ⟨w, hcw, hwx⟩⟩
      · rcases (hcH x).1 hcx with rfl | rfl <;> contradiction
      · rcases (hcH w).1 hcw with rfl | rfl
        · rcases (hbH x).1 hwx with rfl | rfl <;> contradiction
        · exact hwx
  refine ⟨fun w hdw => ?_, hmain⟩
  by_cases hwc : w = c
  · exact Or.inl hwc
  · have hwa : w ≠ a := fun h => by
      subst h; exact hbd ((haH d).1 hdw.symm).symm
    have hwb : w ≠ b := fun h => by
      subst h
      rcases (hbH d).1 hdw.symm with h' | h'
      · exact had h'.symm
      · exact hcd h'.symm
    have hwd : w ≠ d := (H.ne_of_adj hdw).symm
    exact Or.inr ⟨hwa, hwb, hwc, hwd, (hmain w hwa hwb hwc hwd).1 hdw⟩

/- ### Edge-list generators and the constructed graph `target n es` -/

def rectList (s₁ s₂ A B C D : ℕ) : List (ℕ × ℕ) :=
  (List.range B).flatMap fun i => (List.range D).map fun j => (A + s₁ * i, C + s₂ * j)

def triList (s A L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun i =>
    (List.range (L - 1 - i)).map fun d => (A + s * i, A + s * (i + 1 + d))

def diagList (s₁ s₂ A C L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).map fun i => (A + s₁ * i, C + s₂ * i)

def esEdgeList (useSnd : Bool) (mul addN off1 off2 n : ℕ) (es : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  es.zipIdx.map fun p =>
    (addN * n + off1 + mul * (if useSnd then p.1.2 else p.1.1), 7 * n + 8 + 12 * p.2 + off2)

theorem mem_rectList {s₁ s₂ A B C D : ℕ} {e : ℕ × ℕ} :
    e ∈ rectList s₁ s₂ A B C D ↔
      ∃ i < B, ∃ j < D, e = (A + s₁ * i, C + s₂ * j) := by
  simp only [rectList, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩

theorem mem_triList {s A L : ℕ} {e : ℕ × ℕ} :
    e ∈ triList s A L ↔ ∃ i j, i < j ∧ j < L ∧ e = (A + s * i, A + s * j) := by
  simp only [triList, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, d, hd, rfl⟩; exact ⟨i, i + 1 + d, by omega, by omega, rfl⟩
  · rintro ⟨i, j, hij, hj, rfl⟩
    refine ⟨i, by omega, j - i - 1, by omega, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    congr 2; omega

theorem mem_diagList {s₁ s₂ A C L : ℕ} {e : ℕ × ℕ} :
    e ∈ diagList s₁ s₂ A C L ↔ ∃ i < L, e = (A + s₁ * i, C + s₂ * i) := by
  simp only [diagList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

private theorem mem_esEdgeList {useSnd : Bool} {mul addN off1 off2 n : ℕ}
    {es : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ esEdgeList useSnd mul addN off1 off2 n es ↔
      ∃ (r : ℕ) (hr : r < es.length),
        e = (addN * n + off1 + mul * (if useSnd then es[r].2 else es[r].1),
          7 * n + 8 + 12 * r + off2) := by
  simp only [esEdgeList, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨p, r⟩, hget, rfl⟩
    have hr : r < es.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
    rw [List.getElem?_eq_getElem hr] at hget
    injection hget with hp
    subst hp
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(es[r], r), by simp [List.getElem?_eq_getElem hr], rfl⟩

private theorem nodup_rectList {s₁ s₂ A B C D : ℕ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (rectList s₁ s₂ A B C D).Nodup := by
  unfold rectList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_range.map (fun j₁ j₂ h => by
    simp only [Prod.mk.injEq] at h
    exact Nat.eq_of_mul_eq_mul_left hs₂ (by omega)), ?_⟩
  refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne => ?_
  intro e h1 h2
  simp only [List.mem_map, List.mem_range] at h1 h2
  obtain ⟨j₁, _, rfl⟩ := h1
  obtain ⟨j₂, _, he⟩ := h2
  simp only [Prod.mk.injEq] at he
  exact hne (Nat.eq_of_mul_eq_mul_left hs₁ (by omega))

private theorem nodup_triList {s A L : ℕ} (hs : 0 < s) : (triList s A L).Nodup := by
  unfold triList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_range.map (fun d₁ d₂ h => by
    simp only [Prod.mk.injEq] at h
    have := Nat.eq_of_mul_eq_mul_left hs (by omega : s * (i + 1 + d₁) = s * (i + 1 + d₂))
    omega), ?_⟩
  refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne => ?_
  intro e h1 h2
  simp only [List.mem_map, List.mem_range] at h1 h2
  obtain ⟨d₁, _, rfl⟩ := h1
  obtain ⟨d₂, _, he⟩ := h2
  simp only [Prod.mk.injEq] at he
  exact hne (Nat.eq_of_mul_eq_mul_left hs (by omega))

private theorem nodup_diagList {s₁ s₂ A C L : ℕ} (hs₁ : 0 < s₁) :
    (diagList s₁ s₂ A C L).Nodup :=
  List.nodup_range.map fun i₁ i₂ h => by
    simp only [Prod.mk.injEq] at h
    exact Nat.eq_of_mul_eq_mul_left hs₁ (by omega)

private theorem nodup_esEdgeList (useSnd : Bool) (mul addN off1 off2 n : ℕ)
    (es : List (ℕ × ℕ)) :
    (esEdgeList useSnd mul addN off1 off2 n es).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j h
  simp only [esEdgeList, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at h
  exact Fin.ext (by omega)

private theorem nodup_esPair {mul addN off1 off2 n : ℕ} {es : List (ℕ × ℕ)}
    (hmul : 0 < mul) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    (esEdgeList false mul addN off1 off2 n es ++ esEdgeList true mul addN off1 off2 n es).Nodup :=
      by
  rw [List.nodup_append]
  refine ⟨nodup_esEdgeList .., nodup_esEdgeList .., fun e h1 e' h2 hee' => ?_⟩
  subst hee'
  rw [mem_esEdgeList] at h1 h2
  obtain ⟨r₁, hr₁, rfl⟩ := h1
  obtain ⟨r₂, hr₂, he⟩ := h2
  simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
  have hrr : r₁ = r₂ := by omega
  subst hrr
  have hne' := hne es[r₁] (List.getElem_mem hr₁)
  exact hne' (Nat.eq_of_mul_eq_mul_left hmul (by omega))

/- Number of vertices in the constructed GRAPH SQUARE ROOT instance. -/
def numVerts (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := 8 + 7 * n + 12 * es.length

/- The 23 edge buckets of the constructed GRAPH SQUARE ROOT instance. The definition accepts
arbitrary edge lists `es`, and the 23 buckets are pairwise disjoint under the in-range,
distinct-endpoint hypothesis `∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2` of `wellFormed_target`
(which permits reversed or repeated valid edges, but not out-of-range endpoints or self-loops). -/
def targetBuckets (n : ℕ) (es : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  let E₁ := 3 * n + 4
  let M := 1 + n + 3 * es.length
  [ rectList 1 1 0 2 2 (3 * n + 2), triList 1 2 (3 * n + 2),
    rectList 1 4 0 E₁ E₁ M, diagList 4 4 E₁ (E₁ + 1) M,
    diagList 4 4 E₁ (E₁ + 2) M, diagList 4 4 (E₁ + 1) (E₁ + 2) M,
    diagList 4 4 (E₁ + 1) (E₁ + 3) M, diagList 4 4 (E₁ + 2) (E₁ + 3) M,
    rectList 1 1 2 2 (E₁ + 1) 1, rectList 1 4 3 1 (E₁ + 5) n,
    diagList 3 4 4 (E₁ + 5) n, diagList 3 4 5 (E₁ + 5) n,
    diagList 3 4 6 (E₁ + 5) n, rectList 1 4 2 1 (7 * n + 9) (3 * es.length),
    esEdgeList false 3 0 4 1 n es ++ esEdgeList true 3 0 4 1 n es,
    esEdgeList false 3 0 5 5 n es ++ esEdgeList true 3 0 5 5 n es,
    esEdgeList false 3 0 6 9 n es ++ esEdgeList true 3 0 6 9 n es,
    rectList 1 4 E₁ 1 (E₁ + 4) (n + 3 * es.length), triList 4 (E₁ + 4) n,
    triList 4 (7 * n + 8) (3 * es.length),
    esEdgeList false 4 3 8 0 n es ++ esEdgeList true 4 3 8 0 n es,
    esEdgeList false 4 3 8 4 n es ++ esEdgeList true 4 3 8 4 n es,
    esEdgeList false 4 3 8 8 n es ++ esEdgeList true 4 3 8 8 n es ]

def targetEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (targetBuckets n es).flatten

def target (n : ℕ) (es : List (ℕ × ℕ)) : GraphSquareRootInstance :=
  (numVerts n es, targetEdges n es)

private def bucket (n : ℕ) (e : ℕ × ℕ) : ℕ :=
  let E₁ := 3 * n + 4
  let p := e.1; let q := e.2
  if q < E₁ then
    if p < 2 then 0 else 1
  else if p < E₁ then
    if (q - E₁) % 4 = 0 then 2
    else
      let jq := (q - E₁) / 4
      if jq = 0 then 8
      else if jq < 1 + n then
        if p = 3 then 9 else 10 + (p - 4) % 3
      else
        if p = 2 then 13 else 14 + (jq - (1 + n)) % 3
  else
    let rp := (p - E₁) % 4; let rq := (q - E₁) % 4
    if rp = 0 ∧ rq = 1 then 3
    else if rp = 0 ∧ rq = 2 then 4
    else if rp = 1 ∧ rq = 2 then 5
    else if rp = 1 ∧ rq = 3 then 6
    else if rp = 2 ∧ rq = 3 then 7
    else
      let jp := (p - E₁) / 4; let jq := (q - E₁) / 4
      if jp = 0 then 17
      else if jq < 1 + n then 18
      else if 1 + n ≤ jp then 19
      else 20 + (jq - (1 + n)) % 3

private theorem nodup_flatten_of_tags {α : Type*} (tag : α → ℕ) (ls : List (List α))
    (hnd : ∀ (i : ℕ) (hi : i < ls.length), ls[i].Nodup)
    (htag : ∀ (i : ℕ) (hi : i < ls.length), ∀ x ∈ ls[i], tag x = i) :
    ls.flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
    exact hnd i hi
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx1 hx2
    have h1 := htag i hi x hx1
    have h2 := htag j hj x hx2
    omega

private theorem targetEdges_lt {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ e ∈ targetEdges n es, e.1 < e.2 ∧ e.2 < numVerts n es := by
  intro e he
  simp only [targetEdges, targetBuckets, List.mem_flatten, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨l, hl, hel⟩ := he
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_append, mem_rectList, mem_triList, mem_diagList, mem_esEdgeList,
      Bool.false_eq_true, ↓reduceIte] at hel
    unfold numVerts
  all_goals first
    | (rcases hel with ⟨i, hi, j, hj, rfl⟩; dsimp only; omega)
    | (rcases hel with ⟨i, j, hij, hj, rfl⟩; dsimp only; omega)
    | (rcases hel with ⟨i, hi, rfl⟩; dsimp only; omega)
    | (rcases hel with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
        · have hbr := hb es[r] (List.getElem_mem hr)
          dsimp only
          omega)

private theorem targetBuckets_tag_lt {n : ℕ} {es : List (ℕ × ℕ)}
    (i : ℕ) (hi : i < (targetBuckets n es).length) (hi13 : i < 13)
    {e : ℕ × ℕ} (he : e ∈ (targetBuckets n es)[i]) : bucket n e = i := by
  interval_cases i
  all_goals
    simp only [targetBuckets, List.getElem_cons_zero, List.getElem_cons_succ,
      mem_rectList, mem_triList, mem_diagList] at he
  · rcases he with ⟨a, ha, b, hb', rfl⟩
    unfold bucket; dsimp only; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, b, hab, hb', rfl⟩
    unfold bucket; dsimp only; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · rcases he with ⟨a, ha, b, hb', rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, b, hb', rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, b, hb', rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    omega
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    omega
  · rcases he with ⟨a, ha, rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    omega

private theorem targetBuckets_tag_ge {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (i : ℕ) (hi : i < (targetBuckets n es).length) (hi13 : 13 ≤ i)
    {e : ℕ × ℕ} (he : e ∈ (targetBuckets n es)[i]) : bucket n e = i := by
  have hi' : i < 23 := by simpa [targetBuckets] using hi
  interval_cases i
  all_goals
    simp only [targetBuckets, List.getElem_cons_zero, List.getElem_cons_succ, List.mem_append,
      mem_rectList, mem_triList, mem_esEdgeList, Bool.false_eq_true, ↓reduceIte] at he
  · rcases he with ⟨a, ha, b, hb', rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold bucket; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  · rcases he with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold bucket; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  · rcases he with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold bucket; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  · rcases he with ⟨a, ha, b, hb', rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, b, hab, hb', rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rcases he with ⟨a, b, hab, hb', rfl⟩
    unfold bucket; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rcases he with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold bucket; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      omega
  · rcases he with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold bucket; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      omega
  · rcases he with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold bucket; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      omega

private theorem targetEdges_nodup {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (targetEdges n es).Nodup := by
  have hne : ∀ e ∈ es, e.1 ≠ e.2 := fun e he => (hb e he).2.2
  apply nodup_flatten_of_tags (bucket n) (targetBuckets n es)
  · intro i hi
    have hi' : i < 23 := by simpa [targetBuckets] using hi
    interval_cases i
    all_goals first
      | exact nodup_rectList (by omega) (by omega)
      | exact nodup_triList (by omega)
      | exact nodup_diagList (by omega)
      | exact nodup_esPair (by omega) hne
  · intro i hi e he
    by_cases h13 : i < 13
    · exact targetBuckets_tag_lt i hi h13 he
    · exact targetBuckets_tag_ge hb i hi (by omega) he

theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (target n es) := by
  unfold WellFormed target
  dsimp only
  refine ⟨targetEdges_nodup hb, fun e he => ?_⟩
  have hlt := targetEdges_lt hb e he
  exact ⟨by omega, hlt.2, by omega, fun hr => by have := targetEdges_lt hb _ hr; omega⟩

/- ### Subset membership and exact adjacency characterization of `Graph (target n es)` -/

/- Element `u` (with `2 ≤ u < 3 * n + 4`) belongs to subset `j` (with `j < 1 + n + 3 *
es.length`). -/
private def inSubset (n : ℕ) (es : List (ℕ × ℕ)) (j u : ℕ) : Prop :=
  if j = 0 then u = 2 ∨ u = 3
  else if j < 1 + n then
    u = 3 ∨ ∃ k < 3, u = 4 + 3 * (j - 1) + k
  else
    let q := j - (1 + n)
    ∃ hr : q / 3 < es.length,
      u = 2 ∨ u = 4 + 3 * es[q / 3].1 + q % 3 ∨ u = 4 + 3 * es[q / 3].2 + q % 3

private theorem inSubset_nonempty {n : ℕ} {es : List (ℕ × ℕ)} {j : ℕ}
    (hj : j < 1 + n + 3 * es.length) :
    ∃ u, 2 ≤ u ∧ u < 3 * n + 4 ∧ inSubset n es j u := by
  unfold inSubset
  split_ifs with h0 hn
  · exact ⟨2, by omega, by omega, Or.inl rfl⟩
  · exact ⟨3, by omega, by omega, Or.inl rfl⟩
  · exact ⟨2, by omega, by omega, ⟨by omega, Or.inl rfl⟩⟩

private def edgeSpec (n : ℕ) (es : List (ℕ × ℕ)) (p q : ℕ) : Prop :=
  let E₁ := 3 * n + 4
  if q < E₁ then ¬ (p < 2 ∧ q < 2)
  else if p < E₁ then
    (q - E₁) % 4 = 0 ∨ ((q - E₁) % 4 = 1 ∧ 2 ≤ p ∧ inSubset n es ((q - E₁) / 4) p)
  else
    let jp := (p - E₁) / 4; let rp := (p - E₁) % 4
    let jq := (q - E₁) / 4; let rq := (q - E₁) % 4
    if jp = jq then
      (rp = 0 ∧ rq = 1) ∨ (rp = 0 ∧ rq = 2) ∨ (rp = 1 ∧ rq = 2) ∨
      (rp = 1 ∧ rq = 3) ∨ (rp = 2 ∧ rq = 3)
    else
      rp = 0 ∧ rq = 0 ∧ ∃ u, 2 ≤ u ∧ u < E₁ ∧ inSubset n es jp u ∧ inSubset n es jq u

private theorem inSubset_inter_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {jp jq : ℕ} (hjpq : jp < jq) (hjq : jq < 1 + n + 3 * es.length) :
    (∃ u, 2 ≤ u ∧ u < 3 * n + 4 ∧ inSubset n es jp u ∧ inSubset n es jq u) ↔
      jp = 0 ∨ jq < 1 + n ∨ 1 + n ≤ jp ∨
      (1 ≤ jp ∧ jp < 1 + n ∧ 1 + n ≤ jq ∧
        ∃ hr : (jq - (1 + n)) / 3 < es.length,
          jp - 1 = es[(jq - (1 + n)) / 3].1 ∨ jp - 1 = es[(jq - (1 + n)) / 3].2) := by
  constructor
  · rintro ⟨u, hu2, huE, hp, hq⟩
    by_cases h0 : jp = 0
    · exact Or.inl h0
    by_cases hqn : jq < 1 + n
    · exact Or.inr (Or.inl hqn)
    by_cases hpn : 1 + n ≤ jp
    · exact Or.inr (Or.inr (Or.inl hpn))
    right; right; right
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp only [inSubset, h0, ↓reduceIte, show jp < 1 + n by omega] at hp
    simp only [inSubset, show jq ≠ 0 by omega, ↓reduceIte, hqn] at hq
    obtain ⟨hr, hq⟩ := hq
    refine ⟨hr, ?_⟩
    rcases hp with rfl | ⟨k₁, hk₁, rfl⟩
    · rcases hq with h | h | h <;> omega
    · rcases hq with h | h | h
      · omega
      · left; omega
      · right; omega
  · rintro (rfl | hqn | hpn | ⟨hp1, hpn, hqn, hr, heq⟩)
    · by_cases hqn' : jq < 1 + n
      · exact ⟨3, by omega, by omega, by simp [inSubset],
          by simp [inSubset, show jq ≠ 0 by omega, hqn']⟩
      · refine ⟨2, by omega, by omega, by simp [inSubset], ?_⟩
        unfold inSubset; rw [ite_eq_right (by omega), ite_eq_right hqn']
        exact ⟨by omega, Or.inl rfl⟩
    · refine ⟨3, by omega, by omega, ?_, by simp [inSubset, show jq ≠ 0 by omega, hqn]⟩
      unfold inSubset; split_ifs <;> omega
    · refine ⟨2, by omega, by omega, ?_, ?_⟩
      · unfold inSubset; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨by omega, Or.inl rfl⟩
      · unfold inSubset; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨by omega, Or.inl rfl⟩
    · set q := jq - (1 + n)
      set k := q % 3
      have hbr := hb es[q / 3] (List.getElem_mem hr)
      refine ⟨4 + 3 * (jp - 1) + k, by omega, by omega, ?_, ?_⟩
      · simp only [inSubset, show jp ≠ 0 by omega, ↓reduceIte, hpn]
        exact Or.inr ⟨k, by omega, rfl⟩
      · simp only [inSubset, show jq ≠ 0 by omega, ↓reduceIte, show ¬ jq < 1 + n by omega]
        refine ⟨hr, ?_⟩
        rcases heq with h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))

private theorem mem_targetEdges_of_bucket {n : ℕ} {es : List (ℕ × ℕ)} (i : ℕ)
    (hi : i < (targetBuckets n es).length) {e : ℕ × ℕ} (he : e ∈ (targetBuckets n es)[i]) :
    e ∈ targetEdges n es :=
  List.mem_flatten.2 ⟨(targetBuckets n es)[i], List.getElem_mem hi, he⟩

private theorem mem_targetEdges_imp_lt {n : ℕ} {es : List (ℕ × ℕ)}
    {p q : ℕ} (hqV : q < numVerts n es) (i : ℕ) (hi : i < (targetBuckets n es).length)
    (hi13 : i < 13) (hel : (p, q) ∈ (targetBuckets n es)[i]) : edgeSpec n es p q := by
  have hM : (q - (3 * n + 4)) / 4 < 1 + n + 3 * es.length := by unfold numVerts at hqV; omega
  interval_cases i
  all_goals
    simp only [targetBuckets, List.getElem_cons_zero, List.getElem_cons_succ,
      mem_rectList, mem_triList, mem_diagList, Prod.mk.injEq] at hel
  · rcases hel with ⟨i, hi, j, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only; split_ifs <;> omega
  · rcases hel with ⟨i, j, hij, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only; split_ifs <;> omega
  · rcases hel with ⟨i, hi, j, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    left; omega
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only; split_ifs <;> omega
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only; split_ifs <;> omega
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only; split_ifs <;> omega
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only; split_ifs <;> omega
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only; split_ifs <;> omega
  · rcases hel with ⟨i, hi, j, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    right; refine ⟨by omega, by omega, ?_⟩
    have hdiv : (3 * n + 4 + 1 + 1 * j - (3 * n + 4)) / 4 = 0 := by omega
    rw [hdiv]; simp [inSubset]; omega
  · rcases hel with ⟨i, hi, j, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    right; refine ⟨by omega, by omega, ?_⟩
    have hdiv : (3 * n + 4 + 5 + 4 * j - (3 * n + 4)) / 4 = 1 + j := by omega
    rw [hdiv]
    simp only [inSubset, show 1 + j ≠ 0 by omega, show 1 + j < 1 + n by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    left; omega
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    right; refine ⟨by omega, by omega, ?_⟩
    have hdiv : (3 * n + 4 + 5 + 4 * i - (3 * n + 4)) / 4 = 1 + i := by omega
    rw [hdiv]; simp only [inSubset, show 1 + i ≠ 0 by omega, ↓reduceIte, show 1 + i < 1 +
      n by omega]
    exact Or.inr ⟨0, by omega, by omega⟩
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    right; refine ⟨by omega, by omega, ?_⟩
    have hdiv : (3 * n + 4 + 5 + 4 * i - (3 * n + 4)) / 4 = 1 + i := by omega
    rw [hdiv]; simp only [inSubset, show 1 + i ≠ 0 by omega, ↓reduceIte, show 1 + i < 1 +
      n by omega]
    exact Or.inr ⟨1, by omega, by omega⟩
  · rcases hel with ⟨i, hi, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    right; refine ⟨by omega, by omega, ?_⟩
    have hdiv : (3 * n + 4 + 5 + 4 * i - (3 * n + 4)) / 4 = 1 + i := by omega
    rw [hdiv]; simp only [inSubset, show 1 + i ≠ 0 by omega, ↓reduceIte, show 1 + i < 1 +
      n by omega]
    exact Or.inr ⟨2, by omega, by omega⟩

private theorem mem_targetEdges_imp_ge {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {p q : ℕ} (hqV : q < numVerts n es) (i : ℕ) (hi : i < (targetBuckets n es).length)
    (hi13 : 13 ≤ i) (hel : (p, q) ∈ (targetBuckets n es)[i]) : edgeSpec n es p q := by
  have hi' : i < 23 := by simpa [targetBuckets] using hi
  interval_cases i
  all_goals
    simp only [targetBuckets, List.getElem_cons_zero, List.getElem_cons_succ, List.mem_append,
      mem_rectList, mem_triList, mem_esEdgeList, Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq] at hel
  · rcases hel with ⟨i, hi, j, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    right; refine ⟨by omega, by omega, ?_⟩
    have hdiv : (7 * n + 9 + 4 * j - (3 * n + 4)) / 4 = 1 + n + j := by omega
    rw [hdiv]; unfold inSubset; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨by omega, Or.inl (by omega)⟩
  · rcases hel with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold edgeSpec; dsimp only; split_ifs <;> try omega
      right; refine ⟨by omega, by omega, ?_⟩
      have hdiv : (7 * n + 8 + 12 * r + 1 - (3 * n + 4)) / 4 = 1 + n + 3 * r := by omega
      rw [hdiv]; unfold inSubset; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨by omega, ?_⟩
      have hq1 : (1 + n + 3 * r - (1 + n)) / 3 = r := by omega
      have hq2 : (1 + n + 3 * r - (1 + n)) % 3 = 0 := by omega
      simp only [hq1, hq2]; omega
  · rcases hel with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold edgeSpec; dsimp only; split_ifs <;> try omega
      right; refine ⟨by omega, by omega, ?_⟩
      have hdiv : (7 * n + 8 + 12 * r + 5 - (3 * n + 4)) / 4 = 1 + n + 3 * r + 1 := by omega
      rw [hdiv]; unfold inSubset; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨by omega, ?_⟩
      have hq1 : (1 + n + 3 * r + 1 - (1 + n)) / 3 = r := by omega
      have hq2 : (1 + n + 3 * r + 1 - (1 + n)) % 3 = 1 := by omega
      simp only [hq1, hq2]; omega
  · rcases hel with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold edgeSpec; dsimp only; split_ifs <;> try omega
      right; refine ⟨by omega, by omega, ?_⟩
      have hdiv : (7 * n + 8 + 12 * r + 9 - (3 * n + 4)) / 4 = 1 + n + 3 * r + 2 := by omega
      rw [hdiv]; unfold inSubset; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨by omega, ?_⟩
      have hq1 : (1 + n + 3 * r + 2 - (1 + n)) / 3 = r := by omega
      have hq2 : (1 + n + 3 * r + 2 - (1 + n)) % 3 = 2 := by omega
      simp only [hq1, hq2]; omega
  · rcases hel with ⟨i, hi, j, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    refine ⟨by omega, by omega, ?_⟩
    rw [inSubset_inter_iff hb (by omega) (by omega)]
    left; omega
  · rcases hel with ⟨i, j, hij, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    refine ⟨by omega, by omega, ?_⟩
    rw [inSubset_inter_iff hb (by omega) (by omega)]
    right; left; omega
  · rcases hel with ⟨i, j, hij, hj, rfl, rfl⟩; unfold edgeSpec; dsimp only
    split_ifs <;> try omega
    refine ⟨by omega, by omega, ?_⟩
    rw [inSubset_inter_iff hb (by omega) (by omega)]
    right; right; left; omega
  · rcases hel with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold edgeSpec; dsimp only; split_ifs <;> try omega
      refine ⟨by omega, by omega, ?_⟩
      rw [inSubset_inter_iff hb (by omega) (by omega)]
      right; right; right
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have hq1 : ((7 * n + 8 + 12 * r + 0 - (3 * n + 4)) / 4 - (1 + n)) / 3 = r := by omega
      simp only [hq1]; omega
  · rcases hel with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold edgeSpec; dsimp only; split_ifs <;> try omega
      refine ⟨by omega, by omega, ?_⟩
      rw [inSubset_inter_iff hb (by omega) (by omega)]
      right; right; right
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have hq1 : ((7 * n + 8 + 12 * r + 4 - (3 * n + 4)) / 4 - (1 + n)) / 3 = r := by omega
      simp only [hq1]; omega
  · rcases hel with ⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ <;>
    · have hbr := hb es[r] (List.getElem_mem hr)
      unfold edgeSpec; dsimp only; split_ifs <;> try omega
      refine ⟨by omega, by omega, ?_⟩
      rw [inSubset_inter_iff hb (by omega) (by omega)]
      right; right; right
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have hq1 : ((7 * n + 8 + 12 * r + 8 - (3 * n + 4)) / 4 - (1 + n)) / 3 = r := by omega
      simp only [hq1]; omega

private theorem mem_targetEdges_of_spec {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {p q : ℕ} (hpq : p < q) (hqV : q < numVerts n es) (hspec : edgeSpec n es p q) :
    (p, q) ∈ targetEdges n es := by
  have hM : (q - (3 * n + 4)) / 4 < 1 + n + 3 * es.length := by unfold numVerts at hqV; omega
  have hlen : (targetBuckets n es).length = 23 := rfl
  unfold edgeSpec at hspec
  dsimp only at hspec
  split_ifs at hspec with hqE hpE hjpq
  · by_cases hp2 : p < 2
    · exact mem_targetEdges_of_bucket 0 (by omega)
        (mem_rectList.2 ⟨p, hp2, q - 2, by omega, by ext <;> (dsimp only; omega)⟩)
    · exact mem_targetEdges_of_bucket 1 (by omega)
        (mem_triList.2 ⟨p - 2, q - 2, by omega, by omega, by ext <;> (dsimp only; omega)⟩)
  · rcases hspec with hmod0 | ⟨hmod1, hp2, hins⟩
    · exact mem_targetEdges_of_bucket 2 (by omega)
        (mem_rectList.2 ⟨p, hpE, (q - (3 * n + 4)) / 4, hM, by ext <;> (dsimp only; omega)⟩)
    · set j := (q - (3 * n + 4)) / 4
      unfold inSubset at hins
      split_ifs at hins with hj0 hjn
      · exact mem_targetEdges_of_bucket 8 (by omega)
          (mem_rectList.2 ⟨p - 2, by omega, 0, by omega, by ext <;> (dsimp only; omega)⟩)
      · rcases hins with rfl | ⟨k, hk, rfl⟩
        · exact mem_targetEdges_of_bucket 9 (by omega)
            (mem_rectList.2 ⟨0, by omega, j - 1, by omega, Prod.ext rfl (by omega)⟩)
        · interval_cases k
          · exact mem_targetEdges_of_bucket 10 (by omega)
              (mem_diagList.2 ⟨j - 1, by omega, by ext <;> (dsimp only; omega)⟩)
          · exact mem_targetEdges_of_bucket 11 (by omega)
              (mem_diagList.2 ⟨j - 1, by omega, by ext <;> (dsimp only; omega)⟩)
          · exact mem_targetEdges_of_bucket 12 (by omega)
              (mem_diagList.2 ⟨j - 1, by omega, by ext <;> (dsimp only; omega)⟩)
      · obtain ⟨hr, hp'⟩ := hins
        rcases hp' with rfl | h1 | h2
        · exact mem_targetEdges_of_bucket 13 (by omega)
            (mem_rectList.2 ⟨0, by omega, j - (1 + n), by omega, Prod.ext rfl (by omega)⟩)
        · have hk3 : (j - (1 + n)) % 3 < 3 := Nat.mod_lt _ (by omega)
          generalize hkdef : (j - (1 + n)) % 3 = k at hk3 h1
          interval_cases k
          · exact mem_targetEdges_of_bucket 14 (by omega)
              (List.mem_append_left _ (mem_esEdgeList.2 ⟨(j - (1 + n)) / 3, hr, by
                ext <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩))
          · exact mem_targetEdges_of_bucket 15 (by omega)
              (List.mem_append_left _ (mem_esEdgeList.2 ⟨(j - (1 + n)) / 3, hr, by
                ext <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩))
          · exact mem_targetEdges_of_bucket 16 (by omega)
              (List.mem_append_left _ (mem_esEdgeList.2 ⟨(j - (1 + n)) / 3, hr, by
                ext <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩))
        · have hk3 : (j - (1 + n)) % 3 < 3 := Nat.mod_lt _ (by omega)
          generalize hkdef : (j - (1 + n)) % 3 = k at hk3 h2
          interval_cases k
          · exact mem_targetEdges_of_bucket 14 (by omega)
              (List.mem_append_right _ (mem_esEdgeList.2 ⟨(j - (1 + n)) / 3, hr, by
                ext <;> (simp only [↓reduceIte]; omega)⟩))
          · exact mem_targetEdges_of_bucket 15 (by omega)
              (List.mem_append_right _ (mem_esEdgeList.2 ⟨(j - (1 + n)) / 3, hr, by
                ext <;> (simp only [↓reduceIte]; omega)⟩))
          · exact mem_targetEdges_of_bucket 16 (by omega)
              (List.mem_append_right _ (mem_esEdgeList.2 ⟨(j - (1 + n)) / 3, hr, by
                ext <;> (simp only [↓reduceIte]; omega)⟩))
  · set j := (q - (3 * n + 4)) / 4
    rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_targetEdges_of_bucket 3 (by omega)
        (mem_diagList.2 ⟨j, hM, by ext <;> (dsimp only; omega)⟩)
    · exact mem_targetEdges_of_bucket 4 (by omega)
        (mem_diagList.2 ⟨j, hM, by ext <;> (dsimp only; omega)⟩)
    · exact mem_targetEdges_of_bucket 5 (by omega)
        (mem_diagList.2 ⟨j, hM, by ext <;> (dsimp only; omega)⟩)
    · exact mem_targetEdges_of_bucket 6 (by omega)
        (mem_diagList.2 ⟨j, hM, by ext <;> (dsimp only; omega)⟩)
    · exact mem_targetEdges_of_bucket 7 (by omega)
        (mem_diagList.2 ⟨j, hM, by ext <;> (dsimp only; omega)⟩)
  · obtain ⟨hrp, hrq, hinter⟩ := hspec
    have hltj : (p - (3 * n + 4)) / 4 < (q - (3 * n + 4)) / 4 := by omega
    rw [inSubset_inter_iff hb hltj hM] at hinter
    rcases hinter with h0 | hqn | hpn | ⟨hp1, hpn, hqn, hr, heq⟩
    · exact mem_targetEdges_of_bucket 17 (by omega)
        (mem_rectList.2 ⟨0, by omega, (q - (3 * n + 4)) / 4 - 1, by omega,
          by ext <;> (dsimp only; omega)⟩)
    · by_cases hp0 : (p - (3 * n + 4)) / 4 = 0
      · exact mem_targetEdges_of_bucket 17 (by omega)
          (mem_rectList.2 ⟨0, by omega, (q - (3 * n + 4)) / 4 - 1, by omega,
            by ext <;> (dsimp only; omega)⟩)
      · exact mem_targetEdges_of_bucket 18 (by omega)
          (mem_triList.2 ⟨(p - (3 * n + 4)) / 4 - 1, (q - (3 * n + 4)) / 4 - 1,
            by omega, by omega, by ext <;> (dsimp only; omega)⟩)
    · exact mem_targetEdges_of_bucket 19 (by omega)
        (mem_triList.2 ⟨(p - (3 * n + 4)) / 4 - (1 + n), (q - (3 * n + 4)) / 4 - (1 + n),
          by omega, by omega, by ext <;> (dsimp only; omega)⟩)
    · have hk3 : ((q - (3 * n + 4)) / 4 - (1 + n)) % 3 < 3 := Nat.mod_lt _ (by omega)
      rcases heq with h1 | h2
      · generalize hkdef : ((q - (3 * n + 4)) / 4 - (1 + n)) % 3 = k at hk3
        interval_cases k
        · exact mem_targetEdges_of_bucket 20 (by omega)
            (List.mem_append_left _ (mem_esEdgeList.2 ⟨((q - (3 * n + 4)) / 4 - (1 + n)) / 3, hr, by
              ext <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩))
        · exact mem_targetEdges_of_bucket 21 (by omega)
            (List.mem_append_left _ (mem_esEdgeList.2 ⟨((q - (3 * n + 4)) / 4 - (1 + n)) / 3, hr, by
              ext <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩))
        · exact mem_targetEdges_of_bucket 22 (by omega)
            (List.mem_append_left _ (mem_esEdgeList.2 ⟨((q - (3 * n + 4)) / 4 - (1 + n)) / 3, hr, by
              ext <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩))
      · generalize hkdef : ((q - (3 * n + 4)) / 4 - (1 + n)) % 3 = k at hk3
        interval_cases k
        · exact mem_targetEdges_of_bucket 20 (by omega)
            (List.mem_append_right _ (mem_esEdgeList.2 ⟨((q - (3 * n + 4)) / 4 - (1 +
              n)) / 3, hr, by
              ext <;> simp only [↓reduceIte] <;> omega⟩))
        · exact mem_targetEdges_of_bucket 21 (by omega)
            (List.mem_append_right _ (mem_esEdgeList.2 ⟨((q - (3 * n + 4)) / 4 - (1 +
              n)) / 3, hr, by
              ext <;> simp only [↓reduceIte] <;> omega⟩))
        · exact mem_targetEdges_of_bucket 22 (by omega)
            (List.mem_append_right _ (mem_esEdgeList.2 ⟨((q - (3 * n + 4)) / 4 - (1 +
              n)) / 3, hr, by
              ext <;> simp only [↓reduceIte] <;> omega⟩))

private theorem mem_targetEdges_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {p q : ℕ} (hpq : p < q) (hqV : q < numVerts n es) :
    (p, q) ∈ targetEdges n es ↔ edgeSpec n es p q := by
  constructor
  · intro hmem
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
    by_cases h13 : i < 13
    · exact mem_targetEdges_imp_lt hqV i hi h13 hel
    · exact mem_targetEdges_imp_ge hb hqV i hi (by omega) hel
  · exact mem_targetEdges_of_spec hb hpq hqV

private theorem graph_target_adj_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (x y : Fin (numVerts n es)) :
    (Graph (target n es)).Adj x y ↔
      (x.1 < y.1 ∧ edgeSpec n es x.1 y.1) ∨ (y.1 < x.1 ∧ edgeSpec n es y.1 x.1) := by
  simp only [Graph, target, edgeGraph, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨hxy, h | h⟩
    · have hlt := (targetEdges_lt hb _ h).1
      exact Or.inl ⟨hlt, (mem_targetEdges_iff hb hlt y.2).1 h⟩
    · have hlt := (targetEdges_lt hb _ h).1
      exact Or.inr ⟨hlt, (mem_targetEdges_iff hb hlt x.2).1 h⟩
  · rintro (⟨hlt, hs⟩ | ⟨hlt, hs⟩)
    · exact ⟨fun h => by omega, Or.inl ((mem_targetEdges_iff hb hlt y.2).2 hs)⟩
    · exact ⟨fun h => by omega, Or.inr ((mem_targetEdges_iff hb hlt x.2).2 hs)⟩

/- ### Forward direction: 3-colorability implies graph square root feasibility -/

private theorem feasible_of_colorable {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hcol : (edgeGraph n es).Colorable 3) :
    GraphSquareRootFeasible (target n es) := by
  change ∃ H : SimpleGraph (Fin (numVerts n es)), H.square = Graph (target n es)
  obtain ⟨c, hc⟩ := (colorable_iff_exists_colProper hb).1 hcol
  let E₁ := 3 * n + 4
  let V := numVerts n es
  have hV : V = 8 + 7 * n + 12 * es.length := rfl
  let inS1 (u : ℕ) : Prop := u = 2 ∨ ∃ v < n, u = 4 + 3 * v + (c v).1
  let rawH (p q : ℕ) : Prop :=
    p < q ∧
      ((p = 0 ∧ 2 ≤ q ∧ q < 3 * n + 4 ∧ inS1 q) ∨
       (p = 1 ∧ 2 ≤ q ∧ q < 3 * n + 4 ∧ ¬ inS1 q) ∨
       (2 ≤ p ∧ q < 3 * n + 4) ∨
       (2 ≤ p ∧ p < 3 * n + 4 ∧ 3 * n + 4 ≤ q ∧ (q - (3 * n + 4)) % 4 = 0 ∧
          inSubset n es ((q - (3 * n + 4)) / 4) p) ∨
       (3 * n + 4 ≤ p ∧ (p - (3 * n + 4)) / 4 = (q - (3 * n + 4)) / 4 ∧ q = p + 1))
  let H : SimpleGraph (Fin V) := SimpleGraph.fromRel fun x y => rawH x.1 y.1
  have hH_adj : ∀ x y : Fin V, H.Adj x y ↔ rawH x.1 y.1 ∨ rawH y.1 x.1 := by
    intro x y
    simp only [H, SimpleGraph.fromRel_adj, ne_eq]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      intro heq; subst heq
      rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
  have hH_of_lt : ∀ (x y : Fin V), rawH x.1 y.1 → H.Adj x y :=
    fun x y h => (hH_adj x y).2 (Or.inl h)
  have hH_of_gt : ∀ (x y : Fin V), rawH y.1 x.1 → H.Adj x y :=
    fun x y h => (hH_adj x y).2 (Or.inr h)
  have hsplit : ∀ j < 1 + n + 3 * es.length, (∃ u, 2 ≤ u ∧ u < E₁ ∧ inSubset n es j u ∧ inS1 u) ∧
      (∃ u, 2 ≤ u ∧ u < E₁ ∧ inSubset n es j u ∧ ¬ inS1 u) := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0
      refine ⟨⟨2, by omega, by omega, by simp [inSubset], Or.inl rfl⟩,
        ⟨3, by omega, by omega, by simp [inSubset], by
          rintro (h | ⟨v, _, hv⟩) <;> omega⟩⟩
    by_cases hjn : j < 1 + n
    · refine ⟨⟨4 + 3 * (j - 1) + (c (j - 1)).1, by omega, by have := (c (j - 1)).2; omega, ?_,
          Or.inr ⟨j - 1, by omega, rfl⟩⟩, ⟨3, by omega, by omega, by simp [inSubset, h0, hjn], by
          rintro (h | ⟨v, _, hv⟩) <;> omega⟩⟩
      simp only [inSubset, h0, ↓reduceIte, hjn]
      exact Or.inr ⟨(c (j - 1)).1, (c (j - 1)).2, rfl⟩
    · set q := j - (1 + n)
      have hr : q / 3 < es.length := by omega
      have hbr := hb es[q / 3] (List.getElem_mem hr)
      have hne : c es[q / 3].1 ≠ c es[q / 3].2 := hc es[q / 3] (List.getElem_mem hr)
      refine ⟨⟨2, by omega, by omega, ?_, Or.inl rfl⟩, ?_⟩
      · unfold inSubset; rw [ite_eq_right h0, ite_eq_right hjn]; exact ⟨hr, Or.inl rfl⟩
      · by_cases h1 : (c es[q / 3].1).1 = q % 3
        · refine ⟨4 + 3 * es[q / 3].2 + q % 3, by omega, by omega, ?_, ?_⟩
          · simp only [inSubset, h0, ↓reduceIte, hjn]; exact ⟨hr, Or.inr (Or.inr rfl)⟩
          · rintro (h | ⟨v, hv, heq⟩)
            · omega
            · have hv2 : v = es[q / 3].2 := by have := (c v).2; omega
              subst hv2
              have hc2 : (c es[q / 3].2).1 = q % 3 := by omega
              exact hne (Fin.ext (by omega))
        · refine ⟨4 + 3 * es[q / 3].1 + q % 3, by omega, by omega, ?_, ?_⟩
          · simp only [inSubset, h0, ↓reduceIte, hjn]; exact ⟨hr, Or.inr (Or.inl rfl)⟩
          · rintro (h | ⟨v, hv, heq⟩)
            · omega
            · have hv1 : v = es[q / 3].1 := by have := (c v).2; omega
              subst hv1
              exact h1 (by omega)
  have hsq_lt : ∀ x y : Fin V, x.1 < y.1 → (H.square.Adj x y ↔ edgeSpec n es x.1 y.1) := by
    intro x y hxy
    rw [SimpleGraph.square_adj]
    have hne : x ≠ y := fun h => by omega
    constructor
    · rintro ⟨-, hdir | ⟨w, hxw, hwy⟩⟩
      · rw [hH_adj] at hdir
        rcases hdir with ⟨-, h⟩ | ⟨hlt, _⟩
        · unfold edgeSpec; dsimp only
          rcases h with ⟨hx0, hq2, hqE, _⟩ | ⟨hx1, hq2, hqE, _⟩ | ⟨hp2, hqE⟩ |
            ⟨hp2, hpE, hqE, hq0, _⟩ | ⟨hpE, hblk, hsucc⟩
          · simp only [hqE, ↓reduceIte]; omega
          · simp only [hqE, ↓reduceIte]; omega
          · simp only [hqE, ↓reduceIte]; omega
          · have hny : ¬ y.1 < 3 * n + 4 := by omega
            simp only [hny, hpE, ↓reduceIte]; exact Or.inl hq0
          · have hny : ¬ y.1 < 3 * n + 4 := by omega
            have hnx : ¬ x.1 < 3 * n + 4 := by omega
            simp only [hny, hnx, hblk, ↓reduceIte]; omega
        · omega
      · rw [hH_adj] at hxw hwy
        unfold edgeSpec; dsimp only
        by_cases hyE : y.1 < 3 * n + 4
        · simp only [hyE, ↓reduceIte]
          rintro ⟨hx2, hy2⟩
          rcases hxw with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hwy with ⟨_, h2⟩ | ⟨_, h2⟩
          all_goals
            rcases h1 with ⟨_, _, _, hs1⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩ <;>
            rcases h2 with ⟨_, _, _, _⟩ | ⟨_, _, _, hns1⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩ <;>
            first | omega | exact hns1 hs1
        · by_cases hxE : x.1 < 3 * n + 4
          · simp only [hyE, hxE, ↓reduceIte]
            by_cases hy0 : (y.1 - (3 * n + 4)) % 4 = 0
            · exact Or.inl hy0
            · right
              rcases hxw with ⟨hwx, h1⟩ | ⟨hwx, h1⟩ <;> rcases hwy with ⟨hwy', h2⟩ | ⟨hwy', h2⟩
              all_goals
                rcases h1 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _,
                  _⟩ <;>
                rcases h2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _,
                  _⟩ <;>
                first | contradiction | omega
                      | (refine ⟨by omega, by omega, ?_⟩;
                         have hdiv : (y.1 - (3 * n + 4)) / 4 = (w.1 - (3 * n + 4)) / 4 := by omega
                         rwa [hdiv])
          · simp only [hyE, hxE, ↓reduceIte]
            split_ifs with hblk
            · rcases hxw with ⟨hwx, h1⟩ | ⟨hwx, h1⟩ <;> rcases hwy with ⟨hwy', h2⟩ | ⟨hwy', h2⟩
              all_goals
                rcases h1 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _,
                  _⟩ <;>
                rcases h2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _,
                  _⟩ <;>
                omega
            · rcases hxw with ⟨hwx, h1⟩ | ⟨hwx, h1⟩ <;> rcases hwy with ⟨hwy', h2⟩ | ⟨hwy', h2⟩
              all_goals
                rcases h1 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _,
                  _⟩ <;>
                rcases h2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _,
                  _⟩ <;>
                first | omega | exact ⟨by assumption, by assumption, w.1, by omega, by omega,
                  by assumption, by assumption⟩
    · intro hspec
      refine ⟨hne, ?_⟩
      unfold edgeSpec at hspec; dsimp only at hspec
      split_ifs at hspec with hyE hxE hblk
      · -- y < E₁
        by_cases hx2 : 2 ≤ x.1
        · exact Or.inl (hH_of_lt x y ⟨hxy, Or.inr (Or.inr (Or.inl ⟨hx2, hyE⟩))⟩)
        · by_cases hx0 : x.1 = 0
          · by_cases hy1 : inS1 y.1
            · exact Or.inl (hH_of_lt x y ⟨hxy, Or.inl ⟨hx0, by omega, hyE, hy1⟩⟩)
            · refine Or.inr ⟨⟨2, by omega⟩, hH_of_lt _ _ ?_, hH_of_lt _ _ ?_⟩
              · exact ⟨by dsimp; omega, Or.inl ⟨hx0, by dsimp; omega, by dsimp; omega, Or.inl rfl⟩⟩
              · have hy2 : 2 < y.1 := by have : y.1 ≠ 2 := fun h => hy1 (Or.inl h); omega
                exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, hyE⟩))⟩
          · have hx1 : x.1 = 1 := by omega
            by_cases hy1 : inS1 y.1
            · refine Or.inr ⟨⟨3, by omega⟩, hH_of_lt _ _ ?_, ?_⟩
              · exact ⟨by dsimp; omega, Or.inr (Or.inl ⟨hx1, by dsimp; omega, by dsimp; omega, by
                  dsimp [inS1]; rintro (h | ⟨v, _, hv⟩) <;> omega⟩)⟩
              · by_cases hy3 : y.1 = 3
                · exfalso; rcases hy1 with h | ⟨v, _, hv⟩ <;> omega
                · by_cases h3y : 3 < y.1
                  · exact hH_of_lt _ _
                      ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, hyE⟩))⟩
                  · exact hH_of_gt _ _
                      ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega⟩))⟩
            · exact Or.inl (hH_of_lt x y ⟨hxy, Or.inr (Or.inl ⟨hx1, by omega, hyE, hy1⟩)⟩)
      · -- x < E₁ ≤ y
        have hjM : (y.1 - E₁) / 4 < 1 + n + 3 * es.length := by have := y.2; omega
        rcases hspec with hy0 | ⟨hy1, hx2, hins⟩
        · by_cases hx0 : x.1 = 0
          · obtain ⟨⟨u, hu2, huE, huin, huS1⟩, -⟩ := hsplit _ hjM
            refine Or.inr ⟨⟨u, by omega⟩, hH_of_lt _ _ ?_, hH_of_lt _ _ ?_⟩
            · exact ⟨by dsimp; omega, Or.inl ⟨hx0, hu2, huE, huS1⟩⟩
            · exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, huE, by omega, hy0,
              huin⟩)))⟩
          · by_cases hx1 : x.1 = 1
            · obtain ⟨-, ⟨u, hu2, huE, huin, huS2⟩⟩ := hsplit _ hjM
              refine Or.inr ⟨⟨u, by omega⟩, hH_of_lt _ _ ?_, hH_of_lt _ _ ?_⟩
              · exact ⟨by dsimp; omega, Or.inr (Or.inl ⟨hx1, hu2, huE, huS2⟩)⟩
              · exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, huE, by omega, hy0,
                huin⟩)))⟩
            · obtain ⟨u, hu2, huE, huin⟩ := inSubset_nonempty hjM
              by_cases hxu : x.1 = u
              · exact Or.inl (hH_of_lt x y ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hxE,
                by omega, hy0, hxu.symm ▸ huin⟩)))⟩)
              · refine Or.inr ⟨⟨u, by omega⟩, ?_, hH_of_lt _ _ ?_⟩
                · by_cases hlt : x.1 < u
                  · exact hH_of_lt _ _ ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl ⟨by omega, huE⟩))⟩
                  · exact hH_of_gt _ _ ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl ⟨hu2, hxE⟩))⟩
                · exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, huE, by omega, hy0,
                  huin⟩)))⟩
        · refine Or.inr ⟨⟨y.1 - 1, by omega⟩, hH_of_lt _ _ ?_, hH_of_lt _ _ ?_⟩
          · refine ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hx2, hxE, by dsimp; omega,
              by dsimp; omega, ?_⟩)))⟩
            dsimp only
            have hdiv : (y.1 - 1 - E₁) / 4 = (y.1 - (3 * n + 4)) / 4 := by omega
            rw [hdiv]; exact hins
          · exact ⟨by dsimp; omega,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))⟩
      · -- E₁ ≤ x < y, same block
        rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hH_of_lt x y ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hblk,
          by omega⟩)))⟩)
        · refine Or.inr ⟨⟨x.1 + 1, by omega⟩, hH_of_lt _ _ ?_, hH_of_lt _ _ ?_⟩
          · exact ⟨by dsimp; omega,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega, rfl⟩)))⟩
          · exact ⟨by dsimp; omega,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))⟩
        · exact Or.inl (hH_of_lt x y ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hblk,
          by omega⟩)))⟩)
        · refine Or.inr ⟨⟨x.1 + 1, by omega⟩, hH_of_lt _ _ ?_, hH_of_lt _ _ ?_⟩
          · exact ⟨by dsimp; omega,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega, rfl⟩)))⟩
          · exact ⟨by dsimp; omega,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))⟩
        · exact Or.inl (hH_of_lt x y ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hblk,
          by omega⟩)))⟩)
      · -- E₁ ≤ x < y, different blocks
        obtain ⟨hrx, hry, u, hu2, huE, hux, huy⟩ := hspec
        refine Or.inr ⟨⟨u, by omega⟩, hH_of_gt _ _ ?_, hH_of_lt _ _ ?_⟩
        · exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, huE, by omega, hrx, hux⟩)))⟩
        · exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, huE, by omega, hry, huy⟩)))⟩
  refine ⟨H, ?_⟩
  ext x y
  rw [graph_target_adj_iff hb x y]
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · rw [hsq_lt x y hlt]
    exact ⟨fun h => Or.inl ⟨hlt, h⟩, fun h => h.elim And.right (fun h' => absurd hlt (by omega))⟩
  · have hxy : x = y := Fin.ext heq
    subst hxy
    simp
  · rw [H.square.adj_comm, hsq_lt y x hgt]
    exact ⟨fun h => Or.inr ⟨hgt, h⟩, fun h => h.elim (fun h' => absurd hgt (by omega)) And.right⟩

/- ### Backward direction: graph square root feasibility implies 3-colorability -/

private theorem colorable_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfeas : GraphSquareRootFeasible (target n es)) :
    (edgeGraph n es).Colorable 3 := by
  change ∃ H : SimpleGraph (Fin (numVerts n es)), H.square = Graph (target n es) at hfeas
  obtain ⟨H, hsq⟩ := hfeas
  let E₁ := 3 * n + 4
  let V := numVerts n es
  set G : SimpleGraph (Fin V) := Graph (target n es)
  have hV : V = 8 + 7 * n + 12 * es.length := rfl
  have hG : ∀ x y : Fin V, G.Adj x y ↔
      (x.1 < y.1 ∧ edgeSpec n es x.1 y.1) ∨ (y.1 < x.1 ∧ edgeSpec n es y.1 x.1) :=
    graph_target_adj_iff hb
  have hHG : ∀ u v : Fin V, H.Adj u v → G.Adj u v := fun u v h => by
    rw [← hsq]; exact ⟨H.ne_of_adj h, Or.inl h⟩
  have htail : ∀ (j : ℕ) (hj : j < 1 + n + 3 * es.length) (w : Fin V),
      H.Adj ⟨E₁ + 4 * j, by omega⟩ w →
        w.1 = E₁ + 4 * j + 1 ∨ (2 ≤ w.1 ∧ w.1 < E₁ ∧ inSubset n es j w.1) := by
    intro j hj w hDw
    let d : Fin V := ⟨E₁ + 4 * j, by omega⟩
    let c : Fin V := ⟨E₁ + 4 * j + 1, by omega⟩
    let b : Fin V := ⟨E₁ + 4 * j + 2, by omega⟩
    let a : Fin V := ⟨E₁ + 4 * j + 3, by omega⟩
    have haG : ∀ z : Fin V, G.Adj a z ↔ z = b ∨ z = c := by
      intro z
      rw [hG a z]
      constructor
      · rintro (⟨hlt, hs⟩ | ⟨hlt, hs⟩) <;>
        · unfold edgeSpec at hs; dsimp only [a] at hs hlt
          split_ifs at hs
          all_goals first
            | omega
            | (rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                first | (left; ext; dsimp [b]; omega) | (right; ext; dsimp [c]; omega))
      · rintro (rfl | rfl)
        · refine Or.inr ⟨by dsimp [a, b]; omega, ?_⟩
          unfold edgeSpec; dsimp only [a, b]; split_ifs <;> omega
        · refine Or.inr ⟨by dsimp [a, c]; omega, ?_⟩
          unfold edgeSpec; dsimp only [a, c]; split_ifs <;> omega
    have hbG : ∀ z : Fin V, G.Adj b z ↔ z = a ∨ z = c ∨ z = d := by
      intro z
      rw [hG b z]
      constructor
      · rintro (⟨hlt, hs⟩ | ⟨hlt, hs⟩) <;>
        · unfold edgeSpec at hs; dsimp only [b] at hs hlt
          split_ifs at hs
          all_goals first
            | omega
            | (rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                first | (left; ext; dsimp [a]; omega) | (right; left; ext; dsimp [c]; omega) |
                  (right; right; ext; dsimp [d]; omega))
      · rintro (rfl | rfl | rfl)
        · refine Or.inl ⟨by dsimp [a, b]; omega, ?_⟩
          unfold edgeSpec; dsimp only [a, b]; split_ifs <;> omega
        · refine Or.inr ⟨by dsimp [b, c]; omega, ?_⟩
          unfold edgeSpec; dsimp only [b, c]; split_ifs <;> omega
        · refine Or.inr ⟨by dsimp [b, d]; omega, ?_⟩
          unfold edgeSpec; dsimp only [b, d]; split_ifs <;> omega
    have hcOut : ∃ u : Fin V, G.Adj c u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by
      obtain ⟨u, hu2, huE, huin⟩ := inSubset_nonempty hj
      refine ⟨⟨u, by omega⟩, (hG c _).2 (Or.inr ⟨by dsimp [c]; omega, ?_⟩),
        by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega,
        by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega,
        by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega,
        by intro h; have := congrArg Fin.val h; dsimp [d] at this; omega⟩
      unfold edgeSpec; dsimp only [c]; split_ifs <;> try omega
      right; refine ⟨by omega, hu2, ?_⟩
      convert huin using 2; omega
    have htl := (tail_lemma hsq
      (show a ≠ b by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega)
      (show a ≠ c by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega)
      (show a ≠ d by intro h; have := congrArg Fin.val h; dsimp [a, d] at this; omega)
      (show b ≠ c by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega)
      (show b ≠ d by intro h; have := congrArg Fin.val h; dsimp [b, d] at this; omega)
      (show c ≠ d by intro h; have := congrArg Fin.val h; dsimp [c, d] at this; omega)
      haG hbG hcOut).1 w hDw
    rcases htl with rfl | ⟨hwa, hwb, hwc, hwd, hcwG⟩
    · exact Or.inl rfl
    · right
      rw [hG c w] at hcwG
      rcases hcwG with ⟨hlt, hs⟩ | ⟨hlt, hs⟩
      · exfalso
        unfold edgeSpec at hs; dsimp only [c] at hs hlt
        split_ifs at hs
        all_goals first
          | omega
          | (rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
              first | omega | (apply hwb; ext; dsimp [b]; omega)
                    | (apply hwa; ext; dsimp [a]; omega))
      · unfold edgeSpec at hs; dsimp only [c] at hs hlt
        split_ifs at hs with h1 h2 h3
        · omega
        · rcases hs with h | ⟨_, hw2, hins⟩
          · omega
          · exact ⟨hw2, h2, by convert hins using 2; omega⟩
        · exfalso
          rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
            first | omega | (apply hwd; ext; dsimp [d]; omega)
        · exfalso
          rcases hs with ⟨_, _, _⟩; omega
  let v0 : Fin V := ⟨0, by omega⟩
  let v1 : Fin V := ⟨1, by omega⟩
  let v2 : Fin V := ⟨2, by omega⟩
  let v3 : Fin V := ⟨3, by omega⟩
  have hS1S2_notAdj : ¬ G.Adj v0 v1 := by
    rw [hG]; rintro (⟨_, hs⟩ | ⟨hlt, _⟩)
    · unfold edgeSpec at hs; dsimp only [v0, v1] at hs; split_ifs at hs <;> omega
    · dsimp [v0, v1] at hlt; omega
  have hdisj : ∀ u : Fin V, ¬ (H.Adj v0 u ∧ H.Adj v1 u) := by
    intro u ⟨h0, h1⟩
    exact hS1S2_notAdj (by
      rw [← hsq, SimpleGraph.square_adj]
      exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega,
        Or.inr ⟨u, h0, h1.symm⟩⟩)
  have hmeets : ∀ (p : Fin V), p.1 < 2 → ∀ (j : ℕ) (hj : j < 1 + n + 3 * es.length),
      ∃ u : Fin V, 2 ≤ u.1 ∧ u.1 < E₁ ∧ inSubset n es j u.1 ∧ H.Adj p u := by
    intro p hp2 j hj
    have hGpD : G.Adj p ⟨E₁ + 4 * j, by omega⟩ := (hG p _).2 (Or.inl ⟨by dsimp; omega, by
      unfold edgeSpec; dsimp only; split_ifs <;> omega⟩)
    rw [← hsq, SimpleGraph.square_adj] at hGpD
    obtain ⟨-, hdir | ⟨w, hpw, hwD⟩⟩ := hGpD
    · rcases htail j hj p hdir.symm with h | ⟨h, _, _⟩ <;> omega
    · rcases htail j hj w hwD.symm with hwc | ⟨hw2, hwE, hwin⟩
      · exfalso
        have hGpw := hHG p w hpw
        rw [hG p w] at hGpw
        rcases hGpw with ⟨hlt, hs⟩ | ⟨hlt, _⟩
        · unfold edgeSpec at hs; dsimp only at hs
          rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hs
          rcases hs with h | ⟨_, h2, _⟩ <;> omega
        · omega
      · exact ⟨w, hw2, hwE, hwin, hpw⟩
  obtain ⟨u0, hu02, hu0E, hu0in, h0u0⟩ := hmeets v0 (by dsimp [v0]; omega) 0 (by omega)
  obtain ⟨u1, hu12, hu1E, hu1in, h1u1⟩ := hmeets v1 (by dsimp [v1]; omega) 0 (by omega)
  simp only [inSubset, ↓reduceIte] at hu0in hu1in
  let pT : Fin V := if u0.1 = 2 then v0 else v1
  let pF : Fin V := if u0.1 = 2 then v1 else v0
  have hpT2 : pT.1 < 2 := by dsimp only [pT]; split_ifs <;> (dsimp [v0, v1]; omega)
  have hpF2 : pF.1 < 2 := by dsimp only [pF]; split_ifs <;> (dsimp [v0, v1]; omega)
  have hpTF : ∀ u : Fin V, ¬ (H.Adj pT u ∧ H.Adj pF u) := by
    intro u ⟨hT, hF⟩
    dsimp [pT, pF] at hT hF
    split_ifs at hT hF
    · exact hdisj u ⟨hT, hF⟩
    · exact hdisj u ⟨hF, hT⟩
  have hT2 : H.Adj pT v2 := by
    dsimp [pT]
    split_ifs with h
    · exact (Fin.ext h : u0 = v2) ▸ h0u0
    · have hu03 : u0 = v3 := Fin.ext (by dsimp [v3]; omega)
      have hu12' : u1 = v2 := Fin.ext (by
        rcases hu1in with h' | h'
        · exact h'
        · exfalso; exact hdisj v3 ⟨hu03 ▸ h0u0, (Fin.ext h' : u1 = v3) ▸ h1u1⟩)
      exact hu12' ▸ h1u1
  have hF3 : H.Adj pF v3 := by
    dsimp [pF]
    split_ifs with h
    · have hu02' : u0 = v2 := Fin.ext h
      have hu13 : u1 = v3 := Fin.ext (by
        rcases hu1in with h' | h'
        · exfalso; exact hdisj v2 ⟨hu02' ▸ h0u0, (Fin.ext h' : u1 = v2) ▸ h1u1⟩
        · exact h')
      exact hu13 ▸ h1u1
    · exact (Fin.ext (by dsimp [v3]; omega) : u0 = v3) ▸ h0u0
  have hexCol : ∀ (v : ℕ) (_ : v < n), ∃ k : Fin 3, H.Adj pT ⟨4 + 3 * v + k.1, by omega⟩ := by
    intro v hv
    obtain ⟨u, _, _, huin, hTu⟩ := hmeets pT hpT2 (1 + v) (by omega)
    simp only [inSubset, show 1 + v ≠ 0 by omega, ↓reduceIte, show 1 + v < 1 + n by omega] at huin
    rcases huin with h3 | ⟨k, hk, huk⟩
    · exfalso; exact hpTF v3 ⟨(Fin.ext h3 : u = v3) ▸ hTu, hF3⟩
    · refine ⟨⟨k, hk⟩, ?_⟩
      exact (Fin.ext (by dsimp; omega) : u = ⟨4 + 3 * v + k, by omega⟩) ▸ hTu
  classical
  let col : ℕ → Fin 3 := fun v => if hv : v < n then (hexCol v hv).choose else 0
  have hcolT : ∀ (v : ℕ) (_ : v < n), H.Adj pT ⟨4 + 3 * v + (col v).1, by omega⟩ := by
    intro v hv; simp only [col, hv, ↓reduceDIte]; exact (hexCol v hv).choose_spec
  rw [colorable_iff_exists_colProper hb]
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 he
  have hbr := hb es[r] (List.getElem_mem hr)
  intro heq
  set k := (col es[r].1).1
  have hk : k < 3 := (col es[r].1).2
  obtain ⟨u, _, _, huin, hFu⟩ := hmeets pF hpF2 (1 + n + 3 * r + k) (by omega)
  simp only [inSubset, show 1 + n + 3 * r + k ≠ 0 by omega, ↓reduceIte,
    show ¬ 1 + n + 3 * r + k < 1 + n by omega] at huin
  obtain ⟨_, hu'⟩ := huin
  have hq1 : (1 + n + 3 * r + k - (1 + n)) / 3 = r := by omega
  have hq2 : (1 + n + 3 * r + k - (1 + n)) % 3 = k := by omega
  simp only [hq1, hq2] at hu'
  rcases hu' with h2 | h1 | h2
  · exact hpTF v2 ⟨hT2, (Fin.ext h2 : u = v2) ▸ hFu⟩
  · let w1 : Fin V := ⟨4 + 3 * es[r].1 + k, by omega⟩
    exact hpTF w1 ⟨hcolT es[r].1 hbr.1, (Fin.ext (by dsimp [w1]; omega) : u = w1) ▸ hFu⟩
  · have hcol2 : (col es[r].2).1 = k := by rw [← heq]
    let w2 : Fin V := ⟨4 + 3 * es[r].2 + k, by omega⟩
    have hT2' : H.Adj pT w2 := by
      have h := hcolT es[r].2 hbr.2.1
      have heqW : (⟨4 + 3 * es[r].2 + (col es[r].2).1, by omega⟩ : Fin V) = w2 :=
        Fin.ext (by dsimp [w2]; omega)
      exact heqW ▸ h
    exact hpTF w2 ⟨hT2', (Fin.ext (by dsimp [w2]; omega) : u = w2) ▸ hFu⟩

theorem feasible_target_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    GraphSquareRootFeasible (target n es) ↔ (edgeGraph n es).Colorable 3 :=
  ⟨colorable_of_feasible hb, feasible_of_colorable hb⟩

end MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot.Internal
