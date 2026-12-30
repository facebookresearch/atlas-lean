/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small subgraphs of large minimum degree (Erdős Problem 814)

The proof is derived here and works with `d = k - 1`. The cost of a vertex set is the number of
edges that meet it minus `d` times its size.

1. **Cores.** Deleting vertices with at most `d` neighbours left shows that more than
   `d (n - d) + d.choose 2` edges force a nonempty set of minimum degree at least `d + 1`. One more
   edge allows the deletion of one vertex, which settles bounded `n`, and of any set of cost at most
   `1` that leaves at least `d` vertices.
2. **Clusters.** Take a maximal family of disjoint vertex sets of cost at most `1` and bounded size.
   Unless a set of cost at most `1` and linear size can be deleted, no edge joins two clusters, and
   every other vertex `b` has at least `d + 2` *elements*: the edges from `b` to vertices outside
   the clusters, and the clusters adjacent to `b`.
3. **Few vertices in clusters.** Then linearly many vertices without neighbours in clusters can be
   deleted at once, so that every other vertex loses at most one of `d + 2` chosen neighbours.
4. **Many vertices in clusters.** Weigh a cluster by its size. A set of elements and vertices is
   closed if it contains all elements of its vertices and leaves every other vertex at least `d + 1`
   elements; if some element is left, it can be deleted. Take a largest closed set whose excess
   (elements minus `d` times vertices) times any remaining weight is at most its own weight, and add
   the heaviest remaining element. Unless a positive proportion of the weight is already in the set,
   taking vertices with at most `d` elements left then reaches everything, and only few of these
   steps take fewer than `d` new elements. Such a run has a colouring with `d + 3` colours, a few
   light elements staying blank, in which each colour class is closed together with the vertices
   that have only this colour. One class has a positive proportion of the weight.
-/

namespace MathlibExt.GraphTheory.SmallMinDegreeSubgraphErdosProblem814Wanted

open Finset

/-!
Source: T. F. Bloom, Erdős Problems, Problem #814, https://www.erdosproblems.com/814 (status
PROVED). UnsolvedMath record UM-30007046 (`EP-814`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Stated for at least `(k - 1)(n - k + 2) + C(k - 2, 2) + 1` edges, Sauermann's form (deleting edges
reduces it to the exact count, and a subgraph of minimum degree `k` in a subgraph of `G` gives one
in `G`). `n - k + 2` is written `n + 2 - k` to avoid truncated subtraction. The induced subgraph is
on a nonempty vertex set `S`; its minimum degree is the least number of neighbors inside `S`.
Compared with the formal-conjectures statement `ErdosProblems/814.lean` (equivalent to its
`variants.at_least`; no code imported).
-/

open Classical in
/-- Erdős Problem 814: for every `k ≥ 2` there is `c_k > 0` such that every graph with `n ≥ k - 1`
vertices and at least `(k - 1)(n - k + 2) + C(k - 2, 2) + 1` edges has a nonempty vertex set of size
at most `(1 - c_k) n` inducing a subgraph of minimum degree at least `k`. -/
@[expose] public def smallMinDegreeSubgraph : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, k - 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    (k - 1) * (n + 2 - k) + (k - 2).choose 2 + 1 ≤ G.edgeSet.ncard →
      ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ (1 - c) * n ∧
        ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card

section System

variable {α β : Type*}

-- Two colours, blank allowed, do not clash.
private def Apart {γ : Type*} (x y : Option γ) : Prop := x = none ∨ x ≠ y

private theorem Apart.symm {γ : Type*} {x y : Option γ} (h : Apart x y) : Apart y x := by
  unfold Apart at *
  rcases h with rfl | h
  · by_cases hy : y = none
    · exact Or.inl hy
    · exact Or.inr hy
  · exact Or.inr h.symm

-- `A` repeats no non-blank colour.
private def Rainbow {γ : Type*} (χ : α → Option γ) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Apart (χ x) (χ y)

-- `Run E d J₀ L J m`: starting from `J₀`, the vertices of `L` (last first) are taken one after
-- another, each with at most `d` elements left, `J` is reached and the total slack is `m`.
open Classical in
private inductive Run (E : β → Finset α) (d : ℕ) (J₀ : Finset α) : List β → Finset α → ℕ → Prop
  | nil : Run E d J₀ [] J₀ 0
  | cons {L J m b} : Run E d J₀ L J m → (E b \ J).card ≤ d →
      Run E d J₀ (b :: L) (J ∪ E b) (m + (d - (E b \ J).card))

variable {E : β → Finset α} {d : ℕ} {J₀ J : Finset α} {L : List β} {m : ℕ}

open Classical in
private theorem Run.subset (h : Run E d J₀ L J m) : J₀ ⊆ J := by
  induction h with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact ih.trans subset_union_left

open Classical in
private theorem Run.mem_subset (h : Run E d J₀ L J m) : ∀ b ∈ L, E b ⊆ J := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact subset_union_right
    · exact (ih b hb).trans subset_union_left

open Classical in
private theorem Run.card (h : Run E d J₀ L J m) : J.card + m = J₀.card + d * L.length := by
  induction h with
  | nil => simp
  | @cons L J m b _ hb ih =>
    have : (J ∪ E b).card = J.card + (E b \ J).card := by
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
    rw [this, List.length_cons, Nat.mul_succ]
    omega

-- Colours for `S` that are distinct and avoid the colours of `P` and one more.
open Classical in
private theorem exists_fresh {q : ℕ} (χ : α → Option (Fin q)) (P S : Finset α) (o : Option (Fin q))
    (h : P.card + S.card + 1 ≤ q) :
    ∃ f : α → Fin q, Set.InjOn f S ∧ (∀ x ∈ S, ∀ y ∈ P, some (f x) ≠ χ y) ∧
      ∀ x ∈ S, some (f x) ≠ o := by
  let bad : Finset (Fin q) := univ.filter fun c => some c = o ∨ ∃ y ∈ P, some c = χ y
  have hbad : bad.card ≤ P.card + 1 := by
    have h1 : bad.map ⟨some, Option.some_injective _⟩ ⊆ insert o (P.image χ) := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_map.1 hx
      rcases (mem_filter.1 hc).2 with h | ⟨y, hy, h⟩
      · exact mem_insert.2 (Or.inl h)
      · exact mem_insert.2 (Or.inr (mem_image.2 ⟨y, hy, h.symm⟩))
    calc bad.card = (bad.map ⟨some, Option.some_injective _⟩).card := (card_map _).symm
      _ ≤ (insert o (P.image χ)).card := card_le_card h1
      _ ≤ (P.image χ).card + 1 := card_insert_le _ _
      _ ≤ P.card + 1 := by gcongr; exact card_image_le
  have hle : S.card ≤ badᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hle
  let e := S.equivOfCardEq hTc.symm
  have hq : 0 < q := by omega
  refine ⟨fun x => if hx : x ∈ S then (e ⟨x, hx⟩ : Fin q) else ⟨0, hq⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    simp only [hx', hy', dite_eq_left] at hxy
    have := e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this
  · intro x hx y hy hxy
    simp only [hx, dite_eq_left] at hxy
    have h1 := hT (e ⟨x, hx⟩).2
    exact (mem_compl.1 h1) (mem_filter.2 ⟨mem_univ _, Or.inr ⟨y, hy, hxy⟩⟩)
  · intro x hx hxy
    simp only [hx, dite_eq_left] at hxy
    have h1 := hT (e ⟨x, hx⟩).2
    exact (mem_compl.1 h1) (mem_filter.2 ⟨mem_univ _, Or.inl hxy⟩)

-- A vertex is settled when its elements share a colour or `d + 2` of them are rainbow.
private def Settled (E : β → Finset α) (d : ℕ) {γ : Type*} (χ : α → Option γ) (b : β) : Prop :=
  (∃ c, ∀ g ∈ E b, χ g = some c) ∨ ∃ A ⊆ E b, d + 2 ≤ A.card ∧ Rainbow χ A

private theorem Settled.congr {γ : Type*} {χ χ' : α → Option γ} {b : β} (h : Settled E d χ b)
    (hχ : ∀ g ∈ E b, χ' g = χ g) : Settled E d χ' b := by
  rcases h with ⟨c, hc⟩ | ⟨A, hA, hcard, hr⟩
  · exact Or.inl ⟨c, fun g hg => (hχ g hg).trans (hc g hg)⟩
  · refine Or.inr ⟨A, hA, hcard, fun x hx y hy hxy => ?_⟩
    rw [hχ x (hA hx), hχ y (hA hy)]
    exact hr x hx y hy hxy

-- A colouring for a run from `J₀` to `J` through `L`: only elements of `J \ J₀` are coloured, at
-- most `N` of them stay blank, the vertices of `L` are settled and the pairs in `𝒜` do not clash.
open Classical in
private structure RunColoring (E : β → Finset α) (d : ℕ) (J₀ : Finset α) (L : List β) (J : Finset α)
    (𝒜 : Finset (α × α)) (N : ℕ) (χ : α → Option (Fin (d + 3))) : Prop where
  start : ∀ g ∈ J₀, χ g = none
  outside : ∀ g ∉ J, χ g = none
  settled : ∀ b ∈ L, Settled E d χ b
  apart : ∀ p ∈ 𝒜, Apart (χ p.1) (χ p.2)
  blanks : ((J \ J₀).filter fun g => χ g = none).card ≤ N

-- **Colouring a run.** For any set `𝒜` of pairs of distinct elements a run has a colouring with
-- few blanks. At the last vertex `b`, with new elements `S`, a pair of `𝒜` that touches `S` is
-- traded for a pair of earlier elements, one of them in `E b`. If two pairs touch `S`, then `S`
-- stays blank and one pair replaces them, so blanks are paid for by the number of pairs.
open Classical in
private theorem Run.exists_coloring (hE : ∀ b, d + 2 ≤ (E b).card) (h : Run E d J₀ L J m) :
    ∀ 𝒜 : Finset (α × α), (∀ p ∈ 𝒜, p.1 ≠ p.2) →
      ∃ χ, RunColoring E d J₀ L J 𝒜 (d * (𝒜.card + (d + 2) ^ 2 * m)) χ := by
  induction h with
  | nil =>
    intro 𝒜 _
    exact ⟨fun _ => none, ⟨by simp, by simp, by simp, fun _ _ => Or.inl rfl, by simp⟩⟩
  | @cons L J m b hrun hb ih =>
    intro 𝒜 h𝒜
    set S := E b \ J with hS
    set Bk := E b ∩ J with hBk
    have hcard : Bk.card + S.card = (E b).card := card_inter_add_card_sdiff _ _
    have hEb := hE b
    have hBk2 : 2 ≤ Bk.card := by omega
    have hSJ : ∀ g ∈ S, g ∉ J := fun g hg => (mem_sdiff.1 hg).2
    have hBJ : ∀ g ∈ Bk, g ∈ J := fun g hg => (mem_inter.1 hg).2
    have hSJ0 : ∀ g ∈ S, g ∉ J₀ := fun g hg h0 => hSJ g hg (hrun.subset h0)
    have hEbS : ∀ g ∈ E b, g ∈ Bk ∨ g ∈ S := fun g hg => by
      by_cases hgJ : g ∈ J
      · exact Or.inl (mem_inter.2 ⟨hg, hgJ⟩)
      · exact Or.inr (mem_sdiff.2 ⟨hg, hgJ⟩)
    -- the protected set of a slack vertex
    obtain ⟨P, hPB, hPc⟩ := exists_subset_card_eq (show d + 2 - S.card ≤ Bk.card by omega)
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset (α × α), Q = if S.card < d then P.offDiag else ∅ := ⟨_, rfl⟩
    have hQne : ∀ p ∈ Q, p.1 ≠ p.2 := by
      intro p hp
      rw [hQ] at hp
      split_ifs at hp
      · exact (mem_offDiag.1 hp).2.2
      · simp at hp
    have hQc : Q.card ≤ (d + 2) ^ 2 * (d - S.card) := by
      rw [hQ]
      split_ifs with hs
      · have h1 : P.offDiag.card ≤ (d + 2) ^ 2 := by
          rw [offDiag_card, hPc]
          calc _ ≤ (d + 2 - S.card) * (d + 2 - S.card) := Nat.sub_le _ _
            _ ≤ (d + 2) * (d + 2) := by gcongr <;> omega
            _ = _ := by ring
        calc _ ≤ (d + 2) ^ 2 * 1 := by simpa using h1
          _ ≤ _ := by gcongr; omega
      · simp
    -- after the earlier colouring, `b` is monochromatic or has a rainbow set
    have key : ∀ χ₀ : α → Option (Fin (d + 3)), (∀ p ∈ Q, Apart (χ₀ p.1) (χ₀ p.2)) →
        (∃ c, ∀ g ∈ Bk, χ₀ g = some c) ∨
          ∃ P' ⊆ Bk, P'.card = d + 2 - S.card ∧ Rainbow χ₀ P' := by
      intro χ₀ hχ₀
      by_cases hs : S.card < d
      · refine Or.inr ⟨P, hPB, hPc, fun x hx y hy hxy => hχ₀ (x, y) ?_⟩
        rw [hQ, ite_eq_left hs]
        exact mem_offDiag.2 ⟨hx, hy, hxy⟩
      · have hsd : S.card = d := le_antisymm hb (not_lt.1 hs)
        by_cases hmono : ∃ x ∈ Bk, ∃ y ∈ Bk, x ≠ y ∧ Apart (χ₀ x) (χ₀ y)
        · obtain ⟨x, hx, y, hy, hxy, hap⟩ := hmono
          refine Or.inr ⟨{x, y}, ?_, ?_, ?_⟩
          · intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact hx
            · rwa [mem_singleton.1 hz]
          · rw [card_pair hxy]; omega
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · exact hap
            · exact hap.symm
            · exact absurd rfl huv
        · push Not at hmono
          left
          obtain ⟨x, hx⟩ := card_pos.1 (show 0 < Bk.card by omega)
          obtain ⟨y, hy, hyx⟩ := exists_mem_ne (show 1 < Bk.card by omega) x
          have h1 : ∀ u ∈ Bk, ∀ v ∈ Bk, u ≠ v → χ₀ u ≠ none ∧ χ₀ u = χ₀ v := by
            intro u hu v hv huv
            have := hmono u hu v hv huv
            simpa [Apart] using this
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (h1 x hx y hy hyx.symm).1
          refine ⟨c, fun g hg => ?_⟩
          by_cases hgx : g = x
          · rw [hgx, hc]
          · rw [(h1 g hg x hx hgx).2, hc]
    -- colourings of the new elements
    have ext : ∀ χ₀ f : α → Option (Fin (d + 3)),
        (∀ g ∈ J₀, χ₀ g = none) → (∀ g ∉ J, χ₀ g = none) → (∀ b ∈ L, Settled E d χ₀ b) →
        ∃ χ : α → Option (Fin (d + 3)), (∀ g ∈ S, χ g = f g) ∧ (∀ g ∉ S, χ g = χ₀ g) ∧
          (∀ g ∈ J₀, χ g = none) ∧ (∀ g ∉ J ∪ E b, χ g = none) ∧
          (∀ b ∈ L, Settled E d χ b) ∧
          (((J ∪ E b) \ J₀).filter fun g => χ g = none).card ≤
            ((J \ J₀).filter fun g => χ₀ g = none).card + (S.filter fun g => f g = none).card := by
      intro χ₀ f h1 h2 h3
      refine ⟨fun g => if g ∈ S then f g else χ₀ g, fun g hg => ite_eq_left hg,
        fun g hg => ite_eq_right hg, fun g hg => ?_, fun g hg => ?_, fun b' hb' => ?_, ?_⟩
      · simp only [ite_eq_right (fun h => hSJ0 g h hg)]
        exact h1 g hg
      · have hgJ : g ∉ J := fun h => hg (mem_union_left _ h)
        have hgS : g ∉ S := fun h => hg (mem_union_right _ (mem_sdiff.1 h).1)
        simp only [ite_eq_right hgS]
        exact h2 g hgJ
      · refine (h3 b' hb').congr fun g hg => ?_
        have hgS : g ∉ S := fun h => hSJ g h (hrun.mem_subset b' hb' hg)
        simp only [ite_eq_right hgS]
      · rw [← card_union_of_disjoint]
        · refine card_le_card fun g hg => ?_
          obtain ⟨hg, hgn⟩ := mem_filter.1 hg
          obtain ⟨hgu, hg0⟩ := mem_sdiff.1 hg
          by_cases hgS : g ∈ S
          · simp only [ite_eq_left hgS] at hgn
            exact mem_union_right _ (mem_filter.2 ⟨hgS, hgn⟩)
          · simp only [ite_eq_right hgS] at hgn
            have hgJ : g ∈ J := by
              rcases mem_union.1 hgu with h | h
              · exact h
              · by_contra hgJ
                exact hgS (mem_sdiff.2 ⟨h, hgJ⟩)
            exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hgJ, hg0⟩, hgn⟩)
        · refine disjoint_left.2 fun g hg hg' => ?_
          exact hSJ g (mem_filter.1 hg').1 (mem_sdiff.1 (mem_filter.1 hg).1).1
    -- pairs away from `S`, and the extension at `b`
    set 𝒜₁ := 𝒜.filter fun p => ¬ (p.1 ∈ S ∨ p.2 ∈ S) with h𝒜₁
    set 𝒯 := 𝒜.filter fun p => p.1 ∈ S ∨ p.2 ∈ S with h𝒯
    have hsplit : 𝒯.card + 𝒜₁.card = 𝒜.card := card_filter_add_card_filter_not _
    have settle : ∀ (χ χ₀ : α → Option (Fin (d + 3))) (P' : Finset α), P' ⊆ Bk →
        P'.card = d + 2 - S.card → Rainbow χ₀ P' → (∀ g ∉ S, χ g = χ₀ g) →
        (∀ x ∈ S, ∀ y ∈ P' ∪ S, x ≠ y → Apart (χ x) (χ y)) → Settled E d χ b := by
      intro χ χ₀ P' hP' hPc' hr hχ hSr
      refine Or.inr ⟨P' ∪ S, union_subset (hP'.trans inter_subset_left) sdiff_subset, ?_, ?_⟩
      · rw [card_union_of_disjoint (disjoint_left.2 fun g hg hg' => hSJ g hg' (hBJ g (hP' hg)))]
        omega
      · intro x hx y hy hxy
        by_cases hxS : x ∈ S
        · exact hSr x hxS y hy hxy
        by_cases hyS : y ∈ S
        · exact (hSr y hyS x hx hxy.symm).symm
        rw [hχ x hxS, hχ y hyS]
        exact hr x ((mem_union.1 hx).resolve_right hxS) y ((mem_union.1 hy).resolve_right hyS) hxy
    have away : ∀ (χ χ₀ : α → Option (Fin (d + 3))) (𝒜' : Finset (α × α)), 𝒜₁ ⊆ 𝒜' →
        (∀ p ∈ 𝒜', Apart (χ₀ p.1) (χ₀ p.2)) → (∀ g ∉ S, χ g = χ₀ g) →
        (∀ p ∈ 𝒯, Apart (χ p.1) (χ p.2)) → ∀ p ∈ 𝒜, Apart (χ p.1) (χ p.2) := by
      intro χ χ₀ 𝒜' hsub hap hχ hT p hp
      by_cases hpS : p.1 ∈ S ∨ p.2 ∈ S
      · exact hT p (mem_filter.2 ⟨hp, hpS⟩)
      · have hp1 := hap p (hsub (mem_filter.2 ⟨hp, hpS⟩))
        push Not at hpS
        rwa [hχ _ hpS.1, hχ _ hpS.2]
    have hne₁ : ∀ p ∈ 𝒜₁, p.1 ≠ p.2 := fun p hp => h𝒜 p (mem_filter.1 hp).1
    have hmul : (d + 2) ^ 2 * (m + (d - S.card)) =
        (d + 2) ^ 2 * m + (d + 2) ^ 2 * (d - S.card) := Nat.mul_add _ _ _
    have hSd : S.card ≤ d := hb
    -- colouring `S` without blanks
    have full : ∀ (𝒜' : Finset (α × α)) (o : (α → Option (Fin (d + 3))) → Option (Fin (d + 3))),
        𝒜₁ ⊆ 𝒜' → Q ⊆ 𝒜' → (∀ p ∈ 𝒜', p.1 ≠ p.2) → 𝒜'.card ≤ 𝒜.card + Q.card →
        (∀ χ₀ χ : α → Option (Fin (d + 3)), (∀ p ∈ 𝒜', Apart (χ₀ p.1) (χ₀ p.2)) →
          (∀ g ∉ S, χ g = χ₀ g) →
          ((∃ c, (∀ g ∈ Bk, χ₀ g = some c) ∧ ∀ g ∈ S, χ g = some c) ∨
            ((∀ x ∈ S, ∀ y ∈ S, x ≠ y → Apart (χ x) (χ y)) ∧ ∀ x ∈ S, χ x ≠ o χ₀)) →
          ∀ p ∈ 𝒯, Apart (χ p.1) (χ p.2)) →
        ∃ χ, RunColoring E d J₀ (b :: L) (J ∪ E b) 𝒜
          (d * (𝒜.card + (d + 2) ^ 2 * (m + (d - S.card)))) χ := by
      intro 𝒜' o h1 h2 h3 h4 h5
      obtain ⟨χ₀, c1, c2, c3, c4, c5⟩ := ih 𝒜' h3
      have hcount : d * (𝒜'.card + (d + 2) ^ 2 * m) ≤
          d * (𝒜.card + (d + 2) ^ 2 * (m + (d - S.card))) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [hmul]
        omega
      rcases key χ₀ (fun p hp => c4 p (h2 hp)) with ⟨c, hc⟩ | ⟨P', hP', hPc', hr⟩
      · obtain ⟨χ, e1, e2, e3, e4, e5, e6⟩ := ext χ₀ (fun _ => some c) c1 c2 c3
        refine ⟨χ, ⟨e3, e4, ?_, away χ χ₀ 𝒜' h1 c4 e2 (h5 χ₀ χ c4 e2 (Or.inl ⟨c, hc, e1⟩)), ?_⟩⟩
        · intro b' hb'
          rcases List.mem_cons.1 hb' with rfl | hb'
          · refine Or.inl ⟨c, fun g hg => ?_⟩
            rcases hEbS g hg with hg | hg
            · rw [e2 g (fun h => hSJ g h (hBJ g hg)), hc g hg]
            · exact e1 g hg
          · exact e5 b' hb'
        · have : (S.filter fun _ => (some c : Option (Fin (d + 3))) = none).card = 0 := by simp
          omega
      · obtain ⟨f, f1, f2, f3⟩ := exists_fresh χ₀ P' S (o χ₀) (by omega)
        obtain ⟨χ, e1, e2, e3, e4, e5, e6⟩ := ext χ₀ (fun g => some (f g)) c1 c2 c3
        have hSS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Apart (χ x) (χ y) := by
          intro x hx y hy hxy
          rw [e1 x hx, e1 y hy]
          exact Or.inr fun h => hxy (f1 hx hy (Option.some_injective _ h))
        refine ⟨χ, ⟨e3, e4, ?_, away χ χ₀ 𝒜' h1 c4 e2 (h5 χ₀ χ c4 e2 (Or.inr ⟨hSS, ?_⟩)), ?_⟩⟩
        · intro b' hb'
          rcases List.mem_cons.1 hb' with rfl | hb'
          · refine settle χ χ₀ P' hP' hPc' hr e2 fun x hx y hy hxy => ?_
            rcases mem_union.1 hy with hy | hy
            · rw [e1 x hx, e2 y (fun h => hSJ y h (hBJ y (hP' hy)))]
              exact Or.inr (f2 x hx y hy)
            · exact hSS x hx y hy hxy
          · exact e5 b' hb'
        · intro x hx
          rw [e1 x hx]
          exact f3 x hx
        · have : (S.filter fun g => (some (f g) : Option (Fin (d + 3))) = none).card = 0 := by simp
          omega
    -- an extra protected pair
    have extra : ∀ u v : α, u ≠ v → ∃ 𝒜' : Finset (α × α), 𝒜₁ ⊆ 𝒜' ∧ Q ⊆ 𝒜' ∧ (u, v) ∈ 𝒜' ∧
        (∀ p ∈ 𝒜', p.1 ≠ p.2) ∧ 𝒜'.card ≤ 𝒜₁.card + 1 + Q.card := by
      intro u v huv
      refine ⟨insert (u, v) (𝒜₁ ∪ Q), fun p hp => mem_insert_of_mem (mem_union_left _ hp),
        fun p hp => mem_insert_of_mem (mem_union_right _ hp), mem_insert_self _ _, ?_, ?_⟩
      · intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact huv
        · rcases mem_union.1 hp with hp | hp
          · exact hne₁ p hp
          · exact hQne p hp
      · have h1 := card_insert_le (u, v) (𝒜₁ ∪ Q)
        have h2 := card_union_le 𝒜₁ Q
        omega
    obtain ⟨h, hh, h', hh', hne⟩ := one_lt_card.1 (show 1 < Bk.card by omega)
    rcases Nat.lt_or_ge 𝒯.card 2 with hT | hT
    · rcases 𝒯.eq_empty_or_nonempty with hT0 | ⟨⟨g, g'⟩, hgT⟩
      · -- no pair touches `S`
        refine full (𝒜₁ ∪ Q) (fun _ => none) subset_union_left subset_union_right ?_ ?_ ?_
        · intro p hp
          rcases mem_union.1 hp with hp | hp
          · exact hne₁ p hp
          · exact hQne p hp
        · have h2 := card_union_le 𝒜₁ Q
          omega
        · intro χ₀ χ _ _ _ p hp
          rw [hT0] at hp
          simp at hp
      · -- exactly one pair touches `S`
        have hT1 : 𝒯.card = 1 := by
          have := card_pos.2 ⟨_, hgT⟩
          omega
        have honly : ∀ p ∈ 𝒯, p = (g, g') := fun p hp =>
          card_le_one.1 hT1.le p hp _ hgT
        have hgne : g ≠ g' := h𝒜 (g, g') (mem_filter.1 hgT).1
        have one : ∀ s t : α, s ∈ S → t ∉ S → (∀ χ : α → Option (Fin (d + 3)),
            Apart (χ s) (χ t) → Apart (χ g) (χ g')) →
            ∃ χ, RunColoring E d J₀ (b :: L) (J ∪ E b) 𝒜
              (d * (𝒜.card + (d + 2) ^ 2 * (m + (d - S.card)))) χ := by
          intro s t hs ht hst
          obtain ⟨x, hx, hxt⟩ := exists_mem_ne (show 1 < Bk.card by omega) t
          obtain ⟨𝒜', a1, a2, a3, a4, a5⟩ := extra t x hxt.symm
          refine full 𝒜' (fun χ₀ => χ₀ t) a1 a2 a4 (by omega) ?_
          intro χ₀ χ hap hχ hor p hp
          rw [honly p hp]
          refine hst χ ?_
          rw [hχ t ht]
          rcases hor with ⟨c, hc, hcS⟩ | ⟨_, hav⟩
          · have := hap _ a3
            simp only [hc x hx] at this
            rw [hcS s hs]
            exact this.symm
          · exact Or.inr (hav s hs)
        by_cases hgS : g ∈ S
        · by_cases hgS' : g' ∈ S
          · obtain ⟨𝒜', a1, a2, a3, a4, a5⟩ := extra h h' hne
            refine full 𝒜' (fun _ => none) a1 a2 a4 (by omega) ?_
            intro χ₀ χ hap hχ hor p hp
            rw [honly p hp]
            rcases hor with ⟨c, hc, hcS⟩ | ⟨hSS, _⟩
            · have := hap _ a3
              simp [hc h hh, hc h' hh', Apart] at this
            · exact hSS g hgS g' hgS' hgne
          · exact one g g' hgS hgS' fun χ hχ => hχ
        · have hgS' : g' ∈ S := ((mem_filter.1 hgT).2).resolve_left hgS
          exact one g' g hgS' hgS fun χ hχ => hχ.symm
    · -- at least two pairs touch `S`: leave `S` blank
      obtain ⟨𝒜', a1, a2, a3, a4, a5⟩ := extra h h' hne
      obtain ⟨χ₀, c1, c2, c3, c4, c5⟩ := ih 𝒜' a4
      obtain ⟨χ, e1, e2, e3, e4, e5, e6⟩ := ext χ₀ (fun _ => none) c1 c2 c3
      refine ⟨χ, ⟨e3, e4, ?_, away χ χ₀ 𝒜' a1 c4 e2 ?_, ?_⟩⟩
      · intro b' hb'
        rcases List.mem_cons.1 hb' with rfl | hb'
        · rcases key χ₀ (fun p hp => c4 p (a2 hp)) with ⟨c, hc⟩ | ⟨P', hP', hPc', hr⟩
          · have := c4 _ a3
            simp [hc h hh, hc h' hh', Apart] at this
          · exact settle χ χ₀ P' hP' hPc' hr e2 fun x hx y _ _ => Or.inl (e1 x hx)
        · exact e5 b' hb'
      · intro p hp
        rcases (mem_filter.1 hp).2 with h1 | h1
        · exact Or.inl (e1 _ h1)
        · exact Apart.symm (Or.inl (e1 _ h1))
      · have h1 : (S.filter fun _ => (none : Option (Fin (d + 3))) = none).card = S.card := by simp
        have h2 : d * (𝒜'.card + (d + 2) ^ 2 * m) + d ≤
            d * (𝒜.card + (d + 2) ^ 2 * (m + (d - S.card))) := by
          rw [← Nat.mul_succ]
          refine Nat.mul_le_mul_left _ ?_
          rw [hmul]
          omega
        omega

-- Every starting set can be closed up by a run.
open Classical in
private theorem exists_run [Finite β] (E : β → Finset α) (d : ℕ) (J₀ : Finset α) (R₀ : Finset β) :
    ∃ L J m, Run E d J₀ L J m ∧ L.Nodup ∧ (∀ b ∈ L, b ∉ R₀) ∧
      ∀ b ∉ R₀, b ∉ L → d + 1 ≤ (E b \ J).card := by
  have := Fintype.ofFinite β
  have main : ∀ n : ℕ, ∀ L J m, Run E d J₀ L J m → L.Nodup → (∀ b ∈ L, b ∉ R₀) →
      Fintype.card β - L.length = n → ∃ L J m, Run E d J₀ L J m ∧ L.Nodup ∧
        (∀ b ∈ L, b ∉ R₀) ∧ ∀ b ∉ R₀, b ∉ L → d + 1 ≤ (E b \ J).card := by
    intro n
    induction n with
    | zero =>
      intro L J m h hL hR hn
      refine ⟨L, J, m, h, hL, hR, fun b _ hbL => ?_⟩
      have h1 : (b :: L).length ≤ Fintype.card β := (List.nodup_cons.2 ⟨hbL, hL⟩).length_le_card
      rw [List.length_cons] at h1
      omega
    | succ n ih =>
      intro L J m h hL hR hn
      by_cases hc : ∀ b ∉ R₀, b ∉ L → d + 1 ≤ (E b \ J).card
      · exact ⟨L, J, m, h, hL, hR, hc⟩
      · push Not at hc
        obtain ⟨b, hbR, hbL, hb⟩ := hc
        refine ih (b :: L) _ _ (h.cons (Nat.lt_succ_iff.1 hb)) (List.nodup_cons.2 ⟨hbL, hL⟩) ?_ ?_
        · intro b' hb'
          rcases List.mem_cons.1 hb' with rfl | hb'
          · exact hbR
          · exact hR b' hb'
        · rw [List.length_cons]
          omega
  exact main _ [] J₀ 0 Run.nil List.nodup_nil (by simp) rfl

-- A pair of element and vertex sets that can be deleted: chosen vertices lose all their
-- elements, the other vertices keep at least `d + 1`, and something is left.
open Classical in
private structure Closed [Fintype α] (E : β → Finset α) (d : ℕ) (J : Finset α) (R : Finset β) :
    Prop where
  subset : ∀ b ∈ R, E b ⊆ J
  card_le : ∀ b ∉ R, d + 1 ≤ (E b \ J).card
  ne_univ : J ≠ univ

-- Colour classes of a settled colouring are closed.
open Classical in
private theorem closed_colorClass [Fintype α] [Fintype β] {q : ℕ} {χ : α → Option (Fin q)}
    (hE : ∀ b, d + 2 ≤ (E b).card)
    (hχ : ∀ b, (∀ g ∈ E b, χ g = none) ∨ Settled E d χ b) (hn : ∃ e, χ e = none) (c : Fin q) :
    Closed E d (univ.filter fun g => χ g = some c)
      (univ.filter fun b => ∀ g ∈ E b, χ g = some c) := by
  refine ⟨fun b hb g hg => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2 g hg⟩, fun b hb => ?_, ?_⟩
  · have hfull : (∀ g ∈ E b, χ g ≠ some c) →
        d + 1 ≤ (E b \ univ.filter fun g => χ g = some c).card := by
      intro h
      rw [sdiff_eq_self_of_disjoint (disjoint_left.2 fun g hg hg' => h g hg (mem_filter.1 hg').2)]
      have := hE b
      omega
    rcases hχ b with h | ⟨c', hc'⟩ | ⟨A, hA, hcard, hr⟩
    · exact hfull fun g hg => by simp [h g hg]
    · refine hfull fun g hg h => hb (mem_filter.2 ⟨mem_univ _, fun g' hg' => ?_⟩)
      rw [hc' g' hg', ← hc' g hg, h]
    · have h1 : (A ∩ univ.filter fun g => χ g = some c).card ≤ 1 := by
        refine card_le_one.2 fun x hx y hy => ?_
        by_contra hxy
        have hx' := (mem_filter.1 (mem_inter.1 hx).2).2
        have hy' := (mem_filter.1 (mem_inter.1 hy).2).2
        have := hr x (mem_inter.1 hx).1 y (mem_inter.1 hy).1 hxy
        simp [Apart, hx', hy'] at this
      have h2 := card_inter_add_card_sdiff A (univ.filter fun g => χ g = some c)
      have h3 : (A \ univ.filter fun g => χ g = some c).card ≤
          (E b \ univ.filter fun g => χ g = some c).card :=
        card_le_card (sdiff_subset_sdiff hA Subset.rfl)
      omega
  · obtain ⟨e, he⟩ := hn
    intro h
    have := h ▸ mem_univ e
    simp [he] at this

-- **Closed sets of positive proportion.** If every vertex has at least `d + 2` elements, there
-- are at least `d |β| - K` elements and no element is too heavy, some closed set carries a positive
-- proportion of the weight.
open Classical in
private theorem exists_closed [Fintype α] [Fintype β] {K : ℕ} (hE : ∀ b, d + 2 ≤ (E b).card)
    (hK : d * Fintype.card β ≤ Fintype.card α + K) (w : α → ℕ) (hw0 : 0 < ∑ e, w e)
    (hw : ∀ e, (d * (d + 2) ^ 2 * (K + 2) + d + 5) * w e ≤ ∑ e, w e) :
    ∃ J R, Closed E d J R ∧
      ∑ e, w e ≤ (d * (d + 2) ^ 2 * (K + 2) + d + 5) * ∑ e ∈ J, w e := by
  by_contra hcon
  push Not at hcon
  set D := d * (d + 2) ^ 2 with hD
  set C := D * (K + 2) + d + 5 with hC
  set W := ∑ e, w e with hW
  let Inv : Finset α × Finset β → Prop := fun X => Closed E d X.1 X.2 ∧
    ∃ s, X.1.card ≤ d * X.2.card + s ∧ ∀ e ∉ X.1, s * w e ≤ ∑ e ∈ X.1, w e
  have hne : (univ.filter Inv).Nonempty := by
    refine ⟨(∅, ∅), mem_filter.2 ⟨mem_univ _, ⟨by simp, fun b _ => ?_, ?_⟩, 0, by simp, by simp⟩⟩
    · have := hE b
      simp only [sdiff_empty]
      omega
    · intro h
      have h' : (univ : Finset α) = ∅ := h.symm
      rw [hW, h'] at hw0
      simp at hw0
  obtain ⟨⟨J, R⟩, hX, hmax⟩ := exists_max_image _ (fun X : Finset α × Finset β => X.1.card) hne
  obtain ⟨hcl, s, hs, hsw⟩ := (mem_filter.1 hX).2
  simp only at hcl hs hsw
  have hout : (univ \ J).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => hcl.ne_univ (univ_subset_iff.1 h)
  obtain ⟨e, he, hemax⟩ := exists_max_image (univ \ J) w hout
  have heJ : e ∉ J := (mem_sdiff.1 he).2
  have hemax' : ∀ e' ∉ J, w e' ≤ w e := fun e' h => hemax e' (mem_sdiff.2 ⟨mem_univ _, h⟩)
  obtain ⟨L, J', m, hrun, hnd, hLR, hclos⟩ := exists_run E d (insert e J) R
  have hJJ' : insert e J ⊆ J' := hrun.subset
  have hcard := hrun.card
  rw [card_insert_of_notMem heJ] at hcard
  have hRL : (R ∪ L.toFinset).card = R.card + L.length := by
    rw [card_union_of_disjoint (disjoint_right.2 fun b hb => hLR b (List.mem_toFinset.1 hb)),
      List.toFinset_card_of_nodup hnd]
  have hsum : ∑ x ∈ insert e J, w x = w e + ∑ x ∈ J, w x := sum_insert heJ
  -- the run takes everything
  have hJu : J' = univ := by
    by_contra hJu
    have hinv : Inv (J', R ∪ L.toFinset) := by
      refine ⟨⟨fun b hb => ?_, fun b hb => ?_, hJu⟩, s + 1, ?_, fun e' he' => ?_⟩
      · rcases mem_union.1 hb with hb | hb
        · exact (hcl.subset b hb).trans ((subset_insert _ _).trans hJJ')
        · exact hrun.mem_subset b (List.mem_toFinset.1 hb)
      · rw [mem_union, not_or, List.mem_toFinset] at hb
        exact hclos b hb.1 hb.2
      · simp only [hRL, Nat.mul_add]
        omega
      · have h1 : e' ∉ J := fun h => he' (hJJ' (mem_insert_of_mem h))
        have h2 := hsw e' h1
        have h3 := hemax' e' h1
        have h4 : ∑ x ∈ insert e J, w x ≤ ∑ x ∈ J', w x := sum_le_sum_of_subset hJJ'
        simp only [Nat.succ_mul]
        omega
    have h1 := hmax _ (mem_filter.2 ⟨mem_univ _, hinv⟩)
    have h2 := card_le_card hJJ'
    rw [card_insert_of_notMem heJ] at h2
    simp only at h1
    omega
  subst hJu
  have hall : ∀ b, b ∈ R ∨ b ∈ L := by
    intro b
    by_contra h
    rw [not_or] at h
    have := hclos b h.1 h.2
    rw [sdiff_eq_empty_iff_subset.2 (subset_univ _), card_empty] at this
    omega
  have hβ : Fintype.card β = R.card + L.length := by
    rw [← hRL, ← card_univ]
    congr 1
    refine (eq_univ_iff_forall.2 fun b => ?_).symm
    rw [mem_union, List.mem_toFinset]
    exact hall b
  have hm : m ≤ K + s + 1 := by
    rw [card_univ] at hcard
    rw [hβ, Nat.mul_add] at hK
    omega
  obtain ⟨χ, c1, _, c3, _, c5⟩ := hrun.exists_coloring hE ∅ (by simp)
  have hχe : χ e = none := c1 e (mem_insert_self _ _)
  have hsettled : ∀ b, (∀ g ∈ E b, χ g = none) ∨ Settled E d χ b := by
    intro b
    rcases hall b with hb | hb
    · exact Or.inl fun g hg => c1 g (mem_insert_of_mem (hcl.subset b hb hg))
    · exact Or.inr (c3 b hb)
  have hclass : ∀ c, C * ∑ g ∈ univ.filter (fun g => χ g = some c), w g ≤ W := fun c =>
    (hcon _ _ (closed_colorClass hE hsettled ⟨e, hχe⟩ c)).le
  -- the weight outside the classes
  set Bl := (univ \ insert e J).filter fun g => χ g = none with hBl
  have hBlc : Bl.card ≤ D * (K + s + 1) := by
    refine c5.trans ?_
    rw [card_empty, Nat.zero_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  have hBlw : ∑ g ∈ Bl, w g ≤ D * ((K + 1) * w e + ∑ x ∈ J, w x) := by
    calc ∑ g ∈ Bl, w g ≤ Bl.card • w e := by
          refine sum_le_card_nsmul _ _ _ fun g hg => hemax' g fun h => ?_
          exact (mem_sdiff.1 (mem_filter.1 hg).1).2 (mem_insert_of_mem h)
      _ = Bl.card * w e := smul_eq_mul _ _
      _ ≤ D * (K + s + 1) * w e := Nat.mul_le_mul_right _ hBlc
      _ = D * ((K + 1) * w e + s * w e) := by ring
      _ ≤ D * ((K + 1) * w e + ∑ x ∈ J, w x) := by
        have := hsw e heJ
        gcongr
  have htotal : W = ∑ g ∈ insert e J, w g + ∑ g ∈ Bl, w g +
      ∑ c, ∑ g ∈ univ.filter (fun g => χ g = some c), w g := by
    have h1 : W = ∑ o : Option (Fin (d + 3)), ∑ g ∈ univ.filter (fun g => χ g = o), w g :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    rw [h1, Fintype.sum_option]
    congr 1
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_union, hBl, mem_sdiff]
      constructor
      · intro h
        by_cases hg : g ∈ insert e J
        · exact Or.inl hg
        · exact Or.inr ⟨hg, h⟩
      · rintro (h | h)
        · exact c1 g h
        · exact h.2
    · exact disjoint_left.2 fun g hg hg' => (mem_sdiff.1 (mem_filter.1 hg').1).2 hg
  have hclasses : C * ∑ c, ∑ g ∈ univ.filter (fun g => χ g = some c), w g ≤ (d + 3) * W := by
    rw [mul_sum]
    calc _ ≤ ∑ _c : Fin (d + 3), W := sum_le_sum fun c _ => hclass c
      _ = (d + 3) * W := by simp
  have hJW : C * ∑ x ∈ J, w x < W := hcon J R hcl
  have heW : C * w e ≤ W := hw e
  have h1 : C * W ≤ C * (w e + ∑ x ∈ J, w x) + D * ((K + 1) * (C * w e) + C * ∑ x ∈ J, w x) +
      (d + 3) * W := by
    calc C * W = C * (w e + ∑ x ∈ J, w x) + C * ∑ g ∈ Bl, w g +
          C * ∑ c, ∑ g ∈ univ.filter (fun g => χ g = some c), w g := by
          conv_lhs => rw [htotal, hsum]
          ring
      _ ≤ C * (w e + ∑ x ∈ J, w x) + C * (D * ((K + 1) * w e + ∑ x ∈ J, w x)) + (d + 3) * W := by
          gcongr
      _ = _ := by ring
  have h2 : D * ((K + 1) * (C * w e) + C * ∑ x ∈ J, w x) ≤ D * ((K + 1) * W + W) := by
    gcongr
  have h3 : C * W = D * ((K + 1) * W + W) + (d + 3) * W + 2 * W := by
    rw [hC]; ring
  rw [Nat.mul_add] at h1
  omega

end System

section Graph

variable {V : Type*} [Fintype V]

-- Edges of `G` inside `T`.
open Classical in
private noncomputable def edgesIn (G : SimpleGraph V) (T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ T

-- Degree of `v` into `T`.
open Classical in
private noncomputable def degIn (G : SimpleGraph V) (T : Finset V) (v : V) : ℕ :=
  (T.filter (G.Adj v)).card

open Classical in
private theorem edgesIn_univ (G : SimpleGraph V) : edgesIn G univ = G.edgeFinset := by
  simp [edgesIn]

-- The edges inside `T` at a vertex of `T`.
open Classical in
private theorem card_edgesIn_filter (G : SimpleGraph V) (T : Finset V) {v : V} (hv : v ∈ T) :
    ((edgesIn G T).filter fun e => v ∈ e).card = degIn G T v := by
  have himg : (edgesIn G T).filter (fun e => v ∈ e) =
      (T.filter (G.Adj v)).image fun w => s(v, w) := by
    ext e
    induction e with | _ a b
    simp only [edgesIn, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_image, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨hab, ha, hb⟩, rfl | rfl⟩
      · exact ⟨b, ⟨hb, hab⟩, by simp⟩
      · exact ⟨a, ⟨ha, hab.symm⟩, by simp⟩
    · rintro ⟨w, ⟨hw, hvw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hvw, hv, hw⟩, Or.inl rfl⟩
      · exact ⟨⟨hvw.symm, hw, hv⟩, Or.inr rfl⟩
  rw [himg, card_image_of_injective _ fun a b h => Sym2.congr_right.1 h, degIn]

-- Deleting a vertex deletes exactly the edges at it.
open Classical in
private theorem card_edgesIn_erase (G : SimpleGraph V) (T : Finset V) {v : V} (hv : v ∈ T) :
    (edgesIn G T).card = (edgesIn G (T.erase v)).card + degIn G T v := by
  have hrest : (edgesIn G T).filter (fun e => ¬ v ∈ e) = edgesIn G (T.erase v) := by
    ext e
    simp only [edgesIn, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨he, h⟩, hve⟩
      exact ⟨he, fun w hw => ⟨fun h' => hve (h' ▸ hw), h w hw⟩⟩
    · rintro ⟨he, h⟩
      exact ⟨⟨he, fun w hw => (h w hw).2⟩, fun hve => (h v hve).1 rfl⟩
  rw [← card_edgesIn_filter G T hv, ← hrest, add_comm, card_filter_add_card_filter_not]

-- A vertex set `T` spans at most `T.card.choose 2` edges.
open Classical in
private theorem card_edgesIn_le (G : SimpleGraph V) (T : Finset V) :
    (edgesIn G T).card ≤ T.card.choose 2 := by
  induction T using Finset.induction_on with
  | empty =>
    have : edgesIn G (∅ : Finset V) = ∅ := by
      refine filter_eq_empty_iff.2 fun e _ h => ?_
      induction e with | _ a b
      exact absurd (h a (Sym2.mem_mk_left a b)) (notMem_empty a)
    simp [this]
  | insert v T hv ih =>
    rw [card_edgesIn_erase G (insert v T) (mem_insert_self v T), erase_insert hv,
      card_insert_of_notMem hv, show (T.card + 1).choose 2 = T.card + T.card.choose 2 by
        rw [Nat.choose_succ_succ' T.card 1, Nat.choose_one_right]]
    have : degIn G (insert v T) v ≤ T.card := by
      refine card_le_card fun w hw => ?_
      obtain ⟨hw, hvw⟩ := mem_filter.1 hw
      exact (mem_insert.1 hw).resolve_left hvw.ne'
    omega

-- `S` is nonempty and induces minimum degree at least `k`.
private def IsCore (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, k ≤ degIn G S v

-- **Core extraction.** More than `d (|T| - d) + d.choose 2 + j` edges inside `T` force a subset of
-- minimum degree at least `d + 1` with the same surplus `j` of edges.
open Classical in
private theorem exists_core_subset (G : SimpleGraph V) (d j : ℕ) (T : Finset V) (hT : d ≤ T.card)
    (h : d * (T.card - d) + d.choose 2 + j < (edgesIn G T).card) :
    ∃ S ⊆ T, IsCore G (d + 1) S ∧ d ≤ S.card ∧
      d * (S.card - d) + d.choose 2 + j < (edgesIn G S).card := by
  induction hn : T.card - d generalizing T with
  | zero =>
    have := card_edgesIn_le G T
    have h' : T.card = d := by omega
    rw [h'] at this h
    omega
  | succ n ih =>
    by_cases hdeg : ∀ v ∈ T, d + 1 ≤ degIn G T v
    · exact ⟨T, Subset.rfl, ⟨card_pos.1 (by omega), hdeg⟩, hT, h⟩
    · push Not at hdeg
      obtain ⟨v, hv, hlt⟩ := hdeg
      have hc := card_erase_of_mem hv
      have he := card_edgesIn_erase G T hv
      have hn' : (T.erase v).card - d = n := by omega
      rw [hn, Nat.mul_succ] at h
      obtain ⟨S, hS, hk⟩ := ih (T.erase v) (by omega) (by rw [hn']; omega) hn'
      exact ⟨S, hS.trans (erase_subset _ _), hk⟩

-- With one edge more, the subset can be taken proper.
open Classical in
private theorem exists_core_ne_univ (G : SimpleGraph V) (d : ℕ) (hV : d < Fintype.card V)
    (h : d * (Fintype.card V - d) + d.choose 2 + 1 < G.edgeFinset.card) :
    ∃ S : Finset V, IsCore G (d + 1) S ∧ S.card < Fintype.card V := by
  by_cases hdeg : ∃ v, degIn G univ v ≤ d + 1
  · obtain ⟨v, hv⟩ := hdeg
    have he := card_edgesIn_erase G univ (mem_univ v)
    have hc := card_erase_of_mem (mem_univ v)
    rw [edgesIn_univ] at he
    rw [card_univ] at hc
    have hsub : Fintype.card V - d = (univ.erase v).card - d + 1 := by omega
    rw [hsub, Nat.mul_succ] at h
    obtain ⟨S, hS, hk, -, -⟩ := exists_core_subset G d 0 (univ.erase v) (by omega) (by omega)
    exact ⟨S, hk, (card_le_card hS).trans_lt (by omega)⟩
  · push Not at hdeg
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hc := card_erase_of_mem (mem_univ v)
    rw [card_univ] at hc
    refine ⟨univ.erase v, ⟨?_, fun w _ => ?_⟩, by omega⟩
    · have h1 := hdeg v
      obtain ⟨w, hw⟩ := card_pos.1 (show 0 < degIn G univ v by omega)
      exact ⟨w, mem_erase.2 ⟨(mem_filter.1 hw).2.ne', mem_univ w⟩⟩
    · have h1 := hdeg w
      have h2 : degIn G (univ.erase v) w = ((univ.filter (G.Adj w)).erase v).card := by
        rw [degIn, filter_erase]
      have h3 := pred_card_le_card_erase (s := univ.filter (G.Adj w)) (a := v)
      rw [degIn] at h1
      omega

-- Edges with an end in `X`.
open Classical in
private noncomputable def edgesMeeting (G : SimpleGraph V) (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ v ∈ e, v ∈ X

open Classical in
private theorem card_edgesMeeting_add (G : SimpleGraph V) (X : Finset V) :
    (edgesMeeting G X).card + (edgesIn G Xᶜ).card = G.edgeFinset.card := by
  have : edgesIn G Xᶜ = G.edgeFinset.filter fun e => ¬ ∃ v ∈ e, v ∈ X := by
    refine filter_congr fun e _ => ?_
    simp only [mem_compl, not_exists, not_and]
  rw [this, edgesMeeting, card_filter_add_card_filter_not]

-- **Cutting off a cheap set.**
open Classical in
private theorem exists_core_of_cut (G : SimpleGraph V) (d : ℕ) (X : Finset V)
    (h : d * (Fintype.card V - d) + d.choose 2 + 1 < G.edgeFinset.card)
    (hX : (edgesMeeting G X).card ≤ d * X.card + 1) (hXV : X.card + d ≤ Fintype.card V) :
    ∃ S : Finset V, IsCore G (d + 1) S ∧ S.card + X.card ≤ Fintype.card V := by
  have h1 := card_edgesMeeting_add G X
  have h2 : Xᶜ.card = Fintype.card V - X.card := card_compl X
  have h3 : d * (Fintype.card V - d) = d * (Xᶜ.card - d) + d * X.card := by
    rw [← Nat.mul_add]
    congr 1
    omega
  obtain ⟨S, hS, hk, -, -⟩ := exists_core_subset G d 0 Xᶜ (by omega) (by omega)
  exact ⟨S, hk, by have := card_le_card hS; omega⟩

-- A cluster family: disjoint nonempty sets of bounded size that meet few edges.
private structure IsClusterFamily (G : SimpleGraph V) (d m : ℕ) (𝒟 : Finset (Finset V)) : Prop where
  nonempty : ∀ D ∈ 𝒟, D.Nonempty
  card_le : ∀ D ∈ 𝒟, D.card ≤ m
  meeting_le : ∀ D ∈ 𝒟, (edgesMeeting G D).card ≤ d * D.card + 1
  disj : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → Disjoint D D'

-- A union of clusters meets few edges.
open Classical in
private theorem IsClusterFamily.meeting_biUnion_le {G : SimpleGraph V} {d m : ℕ}
    {𝒟 : Finset (Finset V)} (hF : IsClusterFamily G d m 𝒟) {𝒮 : Finset (Finset V)} (h𝒮 : 𝒮 ⊆ 𝒟) :
    (edgesMeeting G (𝒮.biUnion id)).card ≤ d * (𝒮.biUnion id).card + 𝒮.card := by
  have h3 : edgesMeeting G (𝒮.biUnion id) ⊆ 𝒮.biUnion (edgesMeeting G) := by
    intro e he
    obtain ⟨he, v, hve, hv⟩ := mem_filter.1 he
    obtain ⟨D, hD, hvD⟩ := mem_biUnion.1 hv
    exact mem_biUnion.2 ⟨D, hD, mem_filter.2 ⟨he, v, hve, hvD⟩⟩
  calc _ ≤ ∑ D ∈ 𝒮, (edgesMeeting G D).card := (card_le_card h3).trans card_biUnion_le
    _ ≤ ∑ D ∈ 𝒮, (d * D.card + 1) := sum_le_sum fun D hD => hF.meeting_le D (h𝒮 hD)
    _ = d * ∑ D ∈ 𝒮, D.card + 𝒮.card := by rw [sum_add_distrib, ← mul_sum]; simp
    _ = _ := by
      have h6 : (𝒮.biUnion id).card = ∑ D ∈ 𝒮, D.card :=
        card_biUnion fun D hD D' hD' h => hF.disj D (h𝒮 hD) D' (h𝒮 hD') h
      rw [h6]

-- **Maximal cluster families.** Clusters and further vertices cannot be merged into a set of
-- bounded size that meets few edges.
open Classical in
private theorem exists_maximal_clusterFamily [Nonempty V] (G : SimpleGraph V) (d m : ℕ) :
    ∃ 𝒟, IsClusterFamily G d m 𝒟 ∧ ∀ 𝒮 ⊆ 𝒟, ∀ R : Finset V, (∀ v ∈ R, ∀ D ∈ 𝒟, v ∉ D) →
      (R.Nonempty ∨ 2 ≤ 𝒮.card) →
      (edgesMeeting G (R ∪ 𝒮.biUnion id)).card ≤ d * (R ∪ 𝒮.biUnion id).card + 1 →
      m < (R ∪ 𝒮.biUnion id).card := by
  let Φ : Finset (Finset V) → ℤ := fun 𝒟 =>
    (Fintype.card V + 1) * ((𝒟.biUnion id).card : ℤ) - 𝒟.card
  have hne : (univ.filter (IsClusterFamily G d m)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, ⟨by simp, by simp, by simp, by simp⟩⟩⟩
  obtain ⟨𝒟, h𝒟, hmax⟩ := exists_max_image _ Φ hne
  have hF := (mem_filter.1 h𝒟).2
  refine ⟨𝒟, hF, fun 𝒮 h𝒮 R hR hor ht => ?_⟩
  by_contra hle
  push Not at hle
  set X := R ∪ 𝒮.biUnion id with hX
  have hXne : X.Nonempty := by
    rcases hor with h | h
    · exact h.mono subset_union_left
    · obtain ⟨D, hD⟩ := card_pos.1 (show 0 < 𝒮.card by omega)
      obtain ⟨v, hv⟩ := hF.nonempty D (h𝒮 hD)
      exact ⟨v, mem_union_right _ (mem_biUnion.2 ⟨D, hD, hv⟩)⟩
  have hdisj : ∀ D ∈ 𝒟 \ 𝒮, Disjoint D X := by
    intro D hD
    obtain ⟨hD, hD𝒮⟩ := mem_sdiff.1 hD
    refine disjoint_left.2 fun v hv hvX => ?_
    rcases mem_union.1 hvX with h | h
    · exact hR v h D hD hv
    · obtain ⟨D', hD', hvD'⟩ := mem_biUnion.1 h
      exact disjoint_left.1 (hF.disj D hD D' (h𝒮 hD') fun h => hD𝒮 (h ▸ hD')) hv hvD'
  have hXmem : X ∉ 𝒟 \ 𝒮 := fun h => by
    obtain ⟨v, hv⟩ := hXne
    exact disjoint_left.1 (hdisj X h) hv hv
  have hfam : IsClusterFamily G d m (insert X (𝒟 \ 𝒮)) := by
    refine ⟨fun D hD => ?_, fun D hD => ?_, fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
    · rcases mem_insert.1 hD with rfl | hD
      · exact hXne
      · exact hF.nonempty D (mem_sdiff.1 hD).1
    · rcases mem_insert.1 hD with rfl | hD
      · exact hle
      · exact hF.card_le D (mem_sdiff.1 hD).1
    · rcases mem_insert.1 hD with rfl | hD
      · exact ht
      · exact hF.meeting_le D (mem_sdiff.1 hD).1
    · rcases mem_insert.1 hD with rfl | hD <;> rcases mem_insert.1 hD' with rfl | hD'
      · exact absurd rfl hne
      · exact (hdisj D' hD').symm
      · exact hdisj D hD
      · exact hF.disj D (mem_sdiff.1 hD).1 D' (mem_sdiff.1 hD').1 hne
  have h1 := hmax _ (mem_filter.2 ⟨mem_univ _, hfam⟩)
  have hU : (insert X (𝒟 \ 𝒮)).biUnion id = R ∪ 𝒟.biUnion id := by
    ext v
    simp only [mem_biUnion, mem_insert, mem_sdiff, id, mem_union, hX, exists_eq_or_imp]
    constructor
    · rintro ((h | ⟨D, hD, hv⟩) | ⟨D, ⟨hD, _⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨D, h𝒮 hD, hv⟩
      · exact Or.inr ⟨D, hD, hv⟩
    · rintro (h | ⟨D, hD, hv⟩)
      · exact Or.inl (Or.inl h)
      · by_cases h : D ∈ 𝒮
        · exact Or.inl (Or.inr ⟨D, h, hv⟩)
        · exact Or.inr ⟨D, ⟨hD, h⟩, hv⟩
  have hUc : (R ∪ 𝒟.biUnion id).card = R.card + (𝒟.biUnion id).card := by
    refine card_union_of_disjoint (disjoint_left.2 fun v hv hv' => ?_)
    obtain ⟨D, hD, hvD⟩ := mem_biUnion.1 hv'
    exact hR v hv D hD hvD
  have hc1 : (insert X (𝒟 \ 𝒮)).card = (𝒟 \ 𝒮).card + 1 := card_insert_of_notMem hXmem
  have hc2 : (𝒟 \ 𝒮).card + 𝒮.card = 𝒟.card := card_sdiff_add_card_eq_card h𝒮
  have hV : 0 < Fintype.card V := Fintype.card_pos
  simp only [Φ, hU, hUc, hc1] at h1
  push_cast at h1
  have hc2' : ((𝒟 \ 𝒮).card : ℤ) + 𝒮.card = 𝒟.card := by exact_mod_cast hc2
  have hV' : (0 : ℤ) < Fintype.card V := by exact_mod_cast hV
  rcases hor with h | h
  · have h2 : (1 : ℤ) ≤ R.card := by exact_mod_cast card_pos.2 h
    nlinarith
  · have h2 : (2 : ℤ) ≤ 𝒮.card := by exact_mod_cast h
    have h3 : (0 : ℤ) ≤ R.card := by positivity
    nlinarith

-- **Sparse clusters.** If vertices outside `U` have degree at least `d + 2` and at least half of
-- all vertices lie outside `U` and have no neighbour in `U`, a linear number of vertices can go.
open Classical in
private theorem exists_core_of_sparse (G : SimpleGraph V) (d : ℕ) (U : Finset V)
    (hU : ∀ v, d + 1 ≤ degIn G univ v) (hU' : ∀ v ∉ U, d + 2 ≤ degIn G univ v)
    (hV : 0 < Fintype.card V)
    (hhalf : Fintype.card V ≤ 2 * (univ.filter fun v => v ∉ U ∧ ∀ u ∈ U, ¬ G.Adj v u).card) :
    ∃ S : Finset V, IsCore G (d + 1) S ∧
      4 * (1 + 4 * (d + 2) ^ 2) * S.card + Fintype.card V ≤
        4 * (1 + 4 * (d + 2) ^ 2) * Fintype.card V := by
  choose A hA hAc hA0 using fun b : V => show ∃ A ⊆ univ.filter (G.Adj b),
      (b ∉ U → A.card = d + 2) ∧ (b ∈ U → A = ∅) by
    by_cases hb : b ∈ U
    · exact ⟨∅, empty_subset _, fun h => absurd hb h, fun _ => rfl⟩
    · obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (hU' b hb)
      exact ⟨A, hA, fun _ => hAc, fun h => absurd h hb⟩
  have hAle : ∀ b, (A b).card ≤ d + 2 := fun b => by
    by_cases hb : b ∈ U
    · simp [hA0 b hb]
    · exact (hAc b hb).le
  set n := Fintype.card V with hn
  set B' := univ.filter fun v => v ∉ U ∧ ∀ u ∈ U, ¬ G.Adj v u with hB'
  let t : V → ℕ := fun v => (univ.filter fun b => v ∈ A b).card
  have ht : ∑ v, t v ≤ (d + 2) * n := by
    calc ∑ v, t v = ∑ b, (univ.filter fun v => v ∈ A b).card := by
          simp only [t, card_filter]
          exact sum_comm
      _ = ∑ b, (A b).card := by simp
      _ ≤ ∑ _b : V, (d + 2) := sum_le_sum fun b _ => hAle b
      _ = (d + 2) * n := by simp [hn, mul_comm]
  set H := univ.filter fun v => 4 * (d + 2) < t v with hH
  have hHc : 4 * H.card ≤ n := by
    have h1 : H.card * (4 * (d + 2)) ≤ ∑ v ∈ H, t v := by
      simpa using card_nsmul_le_sum H t (4 * (d + 2)) fun v hv => le_of_lt (mem_filter.1 hv).2
    have h2 : ∑ v ∈ H, t v ≤ ∑ v, t v := sum_le_sum_of_subset (subset_univ _)
    have h3 : (d + 2) * (4 * H.card) ≤ (d + 2) * n := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  set B'' := B'.filter fun v => t v ≤ 4 * (d + 2) with hB''
  have hB''c : n ≤ 4 * B''.card := by
    have h1 : B' ⊆ B'' ∪ H := fun v hv => by
      by_cases h : t v ≤ 4 * (d + 2)
      · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    omega
  obtain ⟨𝒮, h𝒮, hmax⟩ := exists_max_image
    (B''.powerset.filter fun 𝒮 => ∀ b, (A b ∩ 𝒮).card ≤ 1) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨h𝒮B, h𝒮1⟩ := mem_filter.1 h𝒮
  rw [mem_powerset] at h𝒮B
  have hcover : B'' ⊆ 𝒮 ∪ 𝒮.biUnion fun s => (univ.filter fun b => s ∈ A b).biUnion A := by
    intro v hv
    by_cases hv𝒮 : v ∈ 𝒮
    · exact mem_union_left _ hv𝒮
    refine mem_union_right _ ?_
    have h1 : ¬ ∀ b, (A b ∩ insert v 𝒮).card ≤ 1 := fun h => by
      have := hmax (insert v 𝒮) (mem_filter.2
        ⟨mem_powerset.2 (insert_subset hv h𝒮B), h⟩)
      rw [card_insert_of_notMem hv𝒮] at this
      omega
    push Not at h1
    obtain ⟨b, hb⟩ := h1
    have hvb : v ∈ A b := by
      by_contra h
      rw [inter_insert_of_notMem h] at hb
      exact absurd (h𝒮1 b) (not_le.2 hb)
    obtain ⟨s, hs, hsv⟩ := exists_mem_ne hb v
    obtain ⟨hsA, hs⟩ := mem_inter.1 hs
    exact mem_biUnion.2 ⟨s, (mem_insert.1 hs).resolve_left hsv,
      mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, hsA⟩, hvb⟩⟩
  have hBS : B''.card ≤ 𝒮.card + 𝒮.card * (4 * (d + 2) * (d + 2)) := by
    refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
    gcongr
    refine card_biUnion_le_card_mul _ _ _ fun s hs => ?_
    refine (card_biUnion_le_card_mul _ _ _ fun b _ => hAle b).trans ?_
    gcongr
    exact (mem_filter.1 (h𝒮B hs)).2
  have hAS : ∀ v ∉ U, d + 1 ≤ (A v \ 𝒮).card := fun v hv => by
    have h1 := card_inter_add_card_sdiff (A v) 𝒮
    have h2 := h𝒮1 v
    have h3 := hAc v hv
    omega
  have h𝒮U : ∀ s ∈ 𝒮, s ∉ U ∧ ∀ u ∈ U, ¬ G.Adj s u := fun s hs =>
    (mem_filter.1 (mem_filter.1 (h𝒮B hs)).1).2
  refine ⟨𝒮ᶜ, ⟨?_, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 hV
    by_cases hv : v ∈ 𝒮
    · obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (A v \ 𝒮).card by
        have := hAS v (h𝒮U v hv).1
        omega)
      exact ⟨w, mem_compl.2 (mem_sdiff.1 hw).2⟩
    · exact ⟨v, mem_compl.2 hv⟩
  · by_cases hvU : v ∈ U
    · refine (hU v).trans (card_le_card fun w hw => ?_)
      have hvw := (mem_filter.1 hw).2
      exact mem_filter.2 ⟨mem_compl.2 fun h => (h𝒮U w h).2 v hvU hvw.symm, hvw⟩
    · refine (hAS v hvU).trans (card_le_card fun w hw => ?_)
      obtain ⟨hw, hw𝒮⟩ := mem_sdiff.1 hw
      exact mem_filter.2 ⟨mem_compl.2 hw𝒮, (mem_filter.1 (hA v hw)).2⟩
  · have h1 : 𝒮ᶜ.card + 𝒮.card = n := by rw [card_compl]; have := card_le_univ 𝒮; omega
    nlinarith

-- Edges inside `S` are the edges of the induced graph.
open Classical in
private theorem card_edgeFinset_induce (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card = (edgesIn G S).card := by
  rw [← card_map (Function.Embedding.sym2Map (Function.Embedding.subtype _))]
  congr 1
  ext e
  induction e with | _ a b
  simp only [edgesIn, mem_map, SimpleGraph.mem_edgeFinset, mem_filter, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨e, he, hab⟩
    induction e with | _ x y
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj, Function.Embedding.sym2Map_apply,
      Sym2.map_mk] at he hab
    rw [← SimpleGraph.mem_edgeSet, ← hab]
    refine ⟨he, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact x.2
    · exact y.2
  · rintro ⟨hab, h⟩
    exact ⟨s(⟨a, h a (Sym2.mem_mk_left _ _)⟩, ⟨b, h b (Sym2.mem_mk_right _ _)⟩), hab, rfl⟩

open Classical in
omit [Fintype V] in
private theorem degIn_induce (G : SimpleGraph V) (S : Finset V) (T : Finset (S : Set V))
    (v : (S : Set V)) :
    degIn (G.induce (S : Set V)) T v = degIn G (T.map (Function.Embedding.subtype _)) v := by
  rw [degIn, degIn, filter_map, card_map]
  rfl

-- Counting in a subtype.
open Classical in
private theorem card_univ_filter_coe {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    [DecidablePred fun x : {x // x ∈ s} => p x.1] :
    (univ.filter fun x : {x // x ∈ s} => p x.1).card = (s.filter p).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
    Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
  tauto

-- **Large clusters.** If the clusters cover many vertices, are pairwise non-adjacent and every
-- other vertex has at least `d + 2` elements, some closed set of at least `m` vertices can go.
open Classical in
private theorem exists_core_of_clusters (G : SimpleGraph V) (d m : ℕ) (hd : d ≤ Fintype.card V)
    (hdeg : ∀ v, d + 1 ≤ degIn G univ v)
    (hG : d * (Fintype.card V - d) < G.edgeFinset.card) {𝒟 : Finset (Finset V)}
    (hF : IsClusterFamily G d m 𝒟)
    (hadj : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → ∀ v ∈ D, ∀ w ∈ D', ¬ G.Adj v w)
    (hel : ∀ b ∉ 𝒟.biUnion id, d + 2 ≤
      (𝒟.filter fun D => ∃ v ∈ D, G.Adj b v).card + degIn G (𝒟.biUnion id)ᶜ b)
    (hm : 0 < m) (hU : (d * (d + 2) ^ 2 * (d * d + 2) + d + 5) * m ≤ (𝒟.biUnion id).card) :
    ∃ S : Finset V, IsCore G (d + 1) S ∧ S.card + m ≤ Fintype.card V := by
  set U := 𝒟.biUnion id with hUdef
  set C := d * (d + 2) ^ 2 * (d * d + 2) + d + 5 with hC
  have hCpos : 0 < C := by omega
  let E : {b // b ∈ Uᶜ} → Finset ({D // D ∈ 𝒟} ⊕ {e // e ∈ edgesIn G Uᶜ}) := fun b =>
    (univ.filter fun D : {D // D ∈ 𝒟} => ∃ v ∈ D.1, G.Adj b.1 v).disjSum
      (univ.filter fun e : {e // e ∈ edgesIn G Uᶜ} => b.1 ∈ e.1)
  let s : {D // D ∈ 𝒟} ⊕ {e // e ∈ edgesIn G Uᶜ} → Finset V := Sum.elim (fun D => D.1) fun _ => ∅
  have hs : ∀ x y, x ≠ y → Disjoint (s x) (s y) := by
    rintro (D | e) (D' | e') hne
    · exact hF.disj D.1 D.2 D'.1 D'.2 fun h => hne (congrArg _ (Subtype.ext h))
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  have hsum : ∀ J : Finset ({D // D ∈ 𝒟} ⊕ {e // e ∈ edgesIn G Uᶜ}),
      ∑ x ∈ J, (s x).card = (J.biUnion s).card := fun J =>
    (card_biUnion fun x _ y _ hxy => hs x y hxy).symm
  have hUs : univ.biUnion s = U := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, hUdef, id]
    constructor
    · rintro ⟨D | e, hv⟩
      · exact ⟨D.1, D.2, hv⟩
      · simp [s] at hv
    · rintro ⟨D, hD, hv⟩
      exact ⟨Sum.inl ⟨D, hD⟩, hv⟩
  have hE : ∀ b, d + 2 ≤ (E b).card := by
    intro b
    have h1 := hel b.1 (mem_compl.1 b.2)
    have h2 : (E b).card = _ := card_disjSum _ _
    refine h1.trans_eq (Eq.trans ?_ h2.symm)
    congr 1
    · exact (card_univ_filter_coe 𝒟 fun D => ∃ v ∈ D, G.Adj b.1 v).symm
    · exact (card_edgesIn_filter G Uᶜ b.2).symm.trans
        (card_univ_filter_coe (edgesIn G Uᶜ) fun e => b.1 ∈ e).symm
  have hK : d * Fintype.card {b // b ∈ Uᶜ} ≤
      Fintype.card ({D // D ∈ 𝒟} ⊕ {e // e ∈ edgesIn G Uᶜ}) + d * d := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, card_compl]
    have h1 := card_edgesMeeting_add G U
    have h2 := hF.meeting_biUnion_le (Subset.refl 𝒟)
    rw [← hUdef] at h2
    have h4 : U.card ≤ Fintype.card V := card_le_univ U
    have h5 : d * (Fintype.card V - U.card) + d * U.card = d * (Fintype.card V - d) + d * d := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      congr 1
      omega
    omega
  have hUpos : 0 < U.card := lt_of_lt_of_le (Nat.mul_pos hCpos hm) hU
  obtain ⟨J, R, hcl, hw⟩ := exists_closed hE hK (fun x => (s x).card)
    (by rw [hsum, hUs]; exact hUpos) (fun x => by
      rw [hsum, hUs]
      refine le_trans ?_ hU
      refine Nat.mul_le_mul_left _ ?_
      rcases x with D | e
      · exact hF.card_le D.1 D.2
      · simp [s])
  rw [hsum, hsum, hUs] at hw
  have hmJ : m ≤ (J.biUnion s).card := Nat.le_of_mul_le_mul_left (hU.trans hw) hCpos
  set T := univ.filter fun v => (∀ x ∈ J, v ∉ s x) ∧ ∀ hv : v ∈ Uᶜ, (⟨v, hv⟩ : {b // b ∈ Uᶜ}) ∉ R
    with hT
  have memT : ∀ v, v ∈ T ↔ (∀ x ∈ J, v ∉ s x) ∧
      ∀ hv : v ∈ Uᶜ, (⟨v, hv⟩ : {b // b ∈ Uᶜ}) ∉ R := fun v => by simp [hT]
  -- a vertex of a surviving cluster survives
  have hclus : ∀ D (hD : D ∈ 𝒟), Sum.inl ⟨D, hD⟩ ∉ J → ∀ v ∈ D, v ∈ T := by
    intro D hD hDJ v hv
    refine (memT v).2 ⟨fun x hx hvx => ?_, fun hvU => ?_⟩
    · have : x ≠ Sum.inl ⟨D, hD⟩ := fun h => hDJ (h ▸ hx)
      exact disjoint_left.1 (hs _ _ this) hvx hv
    · exact absurd (mem_biUnion.2 ⟨D, hD, hv⟩) (mem_compl.1 hvU)
  -- a vertex outside the clusters that is not chosen survives
  have hvert : ∀ v (hv : v ∈ Uᶜ), (⟨v, hv⟩ : {b // b ∈ Uᶜ}) ∉ R → v ∈ T := by
    intro v hv hvR
    refine (memT v).2 ⟨fun x _ hvx => ?_, fun _ => hvR⟩
    rcases x with D | e
    · exact absurd (mem_biUnion.2 ⟨D.1, D.2, hvx⟩) (mem_compl.1 hv)
    · simp [s] at hvx
  have hedge : ∀ e (he : e ∈ edgesIn G Uᶜ), Sum.inr ⟨e, he⟩ ∉ J → ∀ v ∈ e, v ∈ T := by
    intro e he heJ v hv
    have hvU : v ∈ Uᶜ := (mem_filter.1 he).2 v hv
    refine hvert v hvU fun hvR => heJ (hcl.subset _ hvR ?_)
    exact inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, hv⟩)
  refine ⟨T, ⟨?_, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ J := by
      by_contra h
      push Not at h
      exact hcl.ne_univ (eq_univ_iff_forall.2 h)
    rcases x with ⟨D, hD⟩ | ⟨e, he⟩
    · obtain ⟨v, hv⟩ := hF.nonempty D hD
      exact ⟨v, hclus D hD hx v hv⟩
    · induction e with | _ a b
      exact ⟨a, hedge _ he hx a (Sym2.mem_mk_left _ _)⟩
  · obtain ⟨hv1, hv2⟩ := (memT v).1 hv
    by_cases hvU : v ∈ Uᶜ
    · -- one neighbour for each remaining element
      have h1 : d + 1 ≤ (E ⟨v, hvU⟩ \ J).card := by convert hcl.card_le _ (hv2 hvU)
      have h2 : ∀ x ∈ E ⟨v, hvU⟩ \ J, ∃ w, w ∈ T.filter (G.Adj v) ∧
          (Sum.elim (fun D : {D // D ∈ 𝒟} => w ∈ D.1)
            (fun e : {e // e ∈ edgesIn G Uᶜ} => e.1 = s(v, w)) x) := by
        intro x hx
        obtain ⟨hxE, hxJ⟩ := mem_sdiff.1 hx
        rcases x with ⟨D, hD⟩ | ⟨e, he⟩
        · obtain ⟨w, hw, hvw⟩ := (mem_filter.1 (inl_mem_disjSum.1 hxE)).2
          exact ⟨w, mem_filter.2 ⟨hclus D hD hxJ w hw, hvw⟩, hw⟩
        · have hve := (mem_filter.1 (inr_mem_disjSum.1 hxE)).2
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
          have hvw : G.Adj v w := by
            simpa using (mem_filter.1 he).1
          exact ⟨w, mem_filter.2 ⟨hedge _ he hxJ w (Sym2.mem_mk_right _ _), hvw⟩, rfl⟩
      have : Nonempty V := ⟨v⟩
      choose! f hf1 hf2 using h2
      refine h1.trans (card_le_card_of_injOn f hf1 fun x hx y hy hxy => ?_)
      have hx' := hf2 x (mem_coe.1 hx)
      have hy' := hf2 y (mem_coe.1 hy)
      rw [← hxy] at hy'
      rcases x with ⟨D, hD⟩ | ⟨e, he⟩ <;> rcases y with ⟨D', hD'⟩ | ⟨e', he'⟩
      · simp only [Sum.elim_inl] at hx' hy'
        have : D = D' := by
          by_contra h
          exact disjoint_left.1 (hF.disj D hD D' hD' h) hx' hy'
        subst this
        rfl
      · simp only [Sum.elim_inl, Sum.elim_inr] at hx' hy'
        have h3 := (mem_filter.1 he').2 (f (Sum.inl ⟨D, hD⟩))
          ((Sym2.ext_iff.1 hy' _).2 (Sym2.mem_mk_right _ _))
        exact absurd (mem_biUnion.2 ⟨D, hD, hx'⟩) (mem_compl.1 h3)
      · simp only [Sum.elim_inl, Sum.elim_inr] at hx' hy'
        have h3 := (mem_filter.1 he).2 (f (Sum.inr ⟨e, he⟩))
          ((Sym2.ext_iff.1 hx' _).2 (Sym2.mem_mk_right _ _))
        exact absurd (mem_biUnion.2 ⟨D', hD', hy'⟩) (mem_compl.1 h3)
      · simp only [Sum.elim_inr] at hx' hy'
        have : e = e' := hx'.trans hy'.symm
        subst this
        rfl
    · -- a vertex of a surviving cluster keeps all its neighbours
      obtain ⟨D, hD, hvD⟩ := mem_biUnion.1 (not_not.1 fun h => hvU (mem_compl.2 h))
      have hDJ : Sum.inl ⟨D, hD⟩ ∉ J := fun h => hv1 _ h hvD
      refine (hdeg v).trans (card_le_card fun w hw => ?_)
      have hvw := (mem_filter.1 hw).2
      refine mem_filter.2 ⟨?_, hvw⟩
      by_cases hwU : w ∈ Uᶜ
      · refine hvert w hwU fun hwR => hDJ (hcl.subset _ hwR ?_)
        exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, v, hvD, hvw.symm⟩)
      · obtain ⟨D', hD', hwD'⟩ := mem_biUnion.1 (not_not.1 fun h => hwU (mem_compl.2 h))
        have : D = D' := by
          by_contra h
          exact hadj D hD D' hD' h v hvD w hwD' hvw
        subst this
        exact hclus D hD hDJ w hwD'
  · have h1 : Disjoint T (J.biUnion s) := by
      refine disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨x, hx, hvx⟩ := mem_biUnion.1 hv'
      exact ((memT v).1 hv).1 x hx hvx
    have h2 := card_le_univ (T ∪ J.biUnion s)
    rw [card_union_of_disjoint h1] at h2
    omega

-- **A linear saving for minimum degree at least `d + 1`.**
open Classical in
private theorem exists_core_of_minDegree (d : ℕ) (hd : 1 ≤ d) : ∃ q : ℕ, 0 < q ∧
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), q ≤ Fintype.card V →
      (∀ v, d + 1 ≤ degIn G univ v) →
      d * (Fintype.card V - d) + d.choose 2 + 1 < G.edgeFinset.card →
      ∃ S : Finset V, IsCore G (d + 1) S ∧
        q * S.card + Fintype.card V ≤ q * Fintype.card V := by
  obtain ⟨C, hC⟩ : ∃ C, C = d * (d + 2) ^ 2 * (d * d + 2) + d + 5 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (d + 2) * C + 2 * d + 4 := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = 4 * (1 + 4 * (d + 2) ^ 2) := ⟨_, rfl⟩
  refine ⟨2 * Q + q₀, by omega, fun V _ G hn hdeg hG => ?_⟩
  obtain ⟨n, hnV⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hnV] at hn hG ⊢
  have finish : ∀ S : Finset V, IsCore G (d + 1) S → (∃ x q', S.card + x ≤ n ∧ n ≤ q' * x ∧
      q' ≤ 2 * Q + q₀) → ∃ S : Finset V, IsCore G (d + 1) S ∧
        (2 * Q + q₀) * S.card + n ≤ (2 * Q + q₀) * n := by
    rintro S hS ⟨x, q', h1, h2, h3⟩
    refine ⟨S, hS, ?_⟩
    calc (2 * Q + q₀) * S.card + n ≤ (2 * Q + q₀) * S.card + (2 * Q + q₀) * x := by
          gcongr
          exact h2.trans (Nat.mul_le_mul_right _ h3)
      _ = (2 * Q + q₀) * (S.card + x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  obtain ⟨m, hm⟩ : ∃ m, m = n / Q := ⟨_, rfl⟩
  have hQpos : 0 < Q := by omega
  have hmpos : 0 < m := by rw [hm]; exact Nat.div_pos (by omega) hQpos
  have hQm : Q * m ≤ n := by rw [hm]; exact Nat.mul_div_le n Q
  have hnm : n ≤ 2 * Q * m := by
    have h1 : n < Q * (m + 1) := by rw [hm]; exact Nat.lt_mul_div_succ n hQpos
    have h2 : Q * (m + 1) ≤ 2 * Q * m := by nlinarith
    omega
  have hsmall : (2 * d + 4) * m ≤ n := (Nat.mul_le_mul_right m (by omega)).trans hQm
  have hsmall' : 1 + (d + 1) * m + d ≤ n := by nlinarith
  have hCm : 2 * ((d + 2) * (C * m)) ≤ n := by
    refine le_trans ?_ hQm
    rw [hQ]
    nlinarith
  have hV : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  -- a cheap set of moderate size can be cut off
  by_cases hcut : ∃ X : Finset V, (edgesMeeting G X).card ≤ d * X.card + 1 ∧ m < X.card ∧
      X.card + d ≤ n
  · obtain ⟨X, h1, h2, h3⟩ := hcut
    obtain ⟨S, hS, hSX⟩ := exists_core_of_cut G d X (by rwa [← hnV]) h1 (by omega)
    exact finish S hS ⟨m, 2 * Q, by omega, hnm, by omega⟩
  push Not at hcut
  obtain ⟨𝒟, hF, hmax⟩ := exists_maximal_clusterFamily G d m
  obtain ⟨U, hU⟩ : ∃ U, U = 𝒟.biUnion id := ⟨_, rfl⟩
  have hadj : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → ∀ v ∈ D, ∀ w ∈ D', ¬ G.Adj v w := by
    intro D hD D' hD' hne v hv w hw hvw
    have hX : (∅ ∪ ({D, D'} : Finset (Finset V)).biUnion id) = D ∪ D' := by
      simp [biUnion_insert]
    have hc : (D ∪ D').card = D.card + D'.card :=
      card_union_of_disjoint (hF.disj D hD D' hD' hne)
    have ht : (edgesMeeting G (D ∪ D')).card ≤ d * (D ∪ D').card + 1 := by
      have h1 : edgesMeeting G (D ∪ D') = edgesMeeting G D ∪ edgesMeeting G D' := by
        ext e
        simp only [edgesMeeting, mem_filter, mem_union]
        constructor
        · rintro ⟨he, x, hx, h | h⟩
          · exact Or.inl ⟨he, x, hx, h⟩
          · exact Or.inr ⟨he, x, hx, h⟩
        · rintro (⟨he, x, hx, h⟩ | ⟨he, x, hx, h⟩)
          · exact ⟨he, x, hx, Or.inl h⟩
          · exact ⟨he, x, hx, Or.inr h⟩
      have h2 : 0 < (edgesMeeting G D ∩ edgesMeeting G D').card := by
        have he : s(v, w) ∈ G.edgeFinset := by simpa using hvw
        exact card_pos.2 ⟨s(v, w), mem_inter.2
          ⟨mem_filter.2 ⟨he, v, Sym2.mem_mk_left _ _, hv⟩,
            mem_filter.2 ⟨he, w, Sym2.mem_mk_right _ _, hw⟩⟩⟩
      have h3 := card_union_add_card_inter (edgesMeeting G D) (edgesMeeting G D')
      have h4 := hF.meeting_le D hD
      have h5 := hF.meeting_le D' hD'
      rw [h1, hc, Nat.mul_add]
      omega
    have h1 := hmax {D, D'} (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hD
      · rwa [mem_singleton.1 hx]) ∅ (by simp) (Or.inr (card_pair hne).ge)
    rw [hX] at h1
    have h2 := hcut _ ht (h1 ht)
    have h3 := hF.card_le D hD
    have h4 := hF.card_le D' hD'
    nlinarith
  have hbU : ∀ b ∉ U, ∀ D ∈ 𝒟, b ∉ D := fun b hb D hD hbD =>
    hb (hU ▸ mem_biUnion.2 ⟨D, hD, hbD⟩)
  have hel : ∀ b ∉ U, d + 2 ≤
      (𝒟.filter fun D => ∃ v ∈ D, G.Adj b v).card + degIn G Uᶜ b := by
    intro b hb
    by_contra hlt
    push Not at hlt
    set 𝒮 := 𝒟.filter fun D => ∃ v ∈ D, G.Adj b v with h𝒮
    have h𝒮𝒟 : 𝒮 ⊆ 𝒟 := filter_subset _ _
    have hbS : b ∉ 𝒮.biUnion id := fun h => by
      obtain ⟨D, hD, hbD⟩ := mem_biUnion.1 h
      exact hbU b hb D (h𝒮𝒟 hD) hbD
    have hc : ({b} ∪ 𝒮.biUnion id).card = 1 + (𝒮.biUnion id).card := by
      rw [card_union_of_disjoint (disjoint_singleton_left.2 hbS), card_singleton]
    have ht : (edgesMeeting G ({b} ∪ 𝒮.biUnion id)).card ≤ d * ({b} ∪ 𝒮.biUnion id).card + 1 := by
      have h1 : edgesMeeting G ({b} ∪ 𝒮.biUnion id) ⊆
          (edgesIn G Uᶜ).filter (fun e => b ∈ e) ∪ edgesMeeting G (𝒮.biUnion id) := by
        intro e he
        obtain ⟨heG, v, hve, hv⟩ := mem_filter.1 he
        rcases mem_union.1 hv with hv | hv
        · rw [mem_singleton] at hv
          subst hv
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
          have hvw : G.Adj v w := by simpa using heG
          by_cases hw : w ∈ U
          · obtain ⟨D, hD, hwD⟩ := mem_biUnion.1 (hU ▸ hw)
            exact mem_union_right _ (mem_filter.2 ⟨heG, w, Sym2.mem_mk_right _ _,
              mem_biUnion.2 ⟨D, mem_filter.2 ⟨hD, w, hwD, hvw⟩, hwD⟩⟩)
          · refine mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨heG, fun x hx => ?_⟩, hve⟩)
            rcases Sym2.mem_iff.1 hx with rfl | rfl
            · exact mem_compl.2 hb
            · exact mem_compl.2 hw
        · exact mem_union_right _ (mem_filter.2 ⟨heG, v, hve, hv⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      rw [card_edgesIn_filter G Uᶜ (mem_compl.2 hb)] at h2
      have h3 := hF.meeting_biUnion_le h𝒮𝒟
      rw [hc, Nat.mul_add, Nat.mul_one]
      omega
    have h1 := hcut _ ht (hmax 𝒮 h𝒮𝒟 {b} (by
      intro v hv
      rw [mem_singleton.1 hv]
      exact hbU b hb) (Or.inl (singleton_nonempty b)) ht)
    have h2 : (𝒮.biUnion id).card ≤ 𝒮.card * m :=
      card_biUnion_le_card_mul _ _ _ fun D hD => hF.card_le D (h𝒮𝒟 hD)
    have h3 : 𝒮.card * m ≤ (d + 1) * m := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hbig : C * m ≤ U.card
  · obtain ⟨S, hS, hSm⟩ := exists_core_of_clusters G d m (by omega) hdeg
      (by rw [← hnV]; omega) hF hadj (by rwa [← hU]) hmpos (by rwa [← hU, ← hC])
    exact finish S hS ⟨m, 2 * Q, by omega, hnm, by omega⟩
  push Not at hbig
  -- few vertices lie in clusters
  have h𝒟U : 𝒟.card ≤ U.card := by
    have h6 : (𝒟.biUnion id).card = ∑ D ∈ 𝒟, D.card :=
      card_biUnion fun D hD D' hD' h => hF.disj D hD D' hD' h
    rw [hU, h6, card_eq_sum_ones]
    exact sum_le_sum fun D hD => card_pos.2 (hF.nonempty D hD)
  have htU : (edgesMeeting G U).card ≤ (d + 1) * U.card := by
    have := hF.meeting_biUnion_le (Subset.refl 𝒟)
    rw [← hU] at this
    rw [Nat.succ_mul]
    omega
  have hhalf : Fintype.card V ≤
      2 * (univ.filter fun v => v ∉ U ∧ ∀ u ∈ U, ¬ G.Adj v u).card := by
    set B' := univ.filter fun v => v ∉ U ∧ ∀ u ∈ U, ¬ G.Adj v u with hB'
    set N := univ.filter fun v => v ∉ U ∧ ∃ u ∈ U, G.Adj v u with hN
    have h1 : (univ : Finset V) ⊆ B' ∪ (U ∪ N) := by
      intro v _
      by_cases hv : v ∈ U
      · exact mem_union_right _ (mem_union_left _ hv)
      by_cases h : ∃ u ∈ U, G.Adj v u
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hv, h⟩))
      · push Not at h
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hv, h⟩)
    have h2 := (card_le_card h1).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have h3 : N.card ≤ (edgesMeeting G U).card := by
      have h4 : ∀ v ∈ N, ∃ u ∈ U, G.Adj v u := fun v hv => (mem_filter.1 hv).2.2
      choose! f hf1 hf2 using h4
      refine card_le_card_of_injOn (fun v => s(v, f v)) (fun v hv => ?_) fun v hv v' hv' h => ?_
      · exact mem_coe.2 (mem_filter.2 ⟨by simpa using hf2 v hv, f v, Sym2.mem_mk_right _ _,
          hf1 v hv⟩)
      · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd (h ▸ hf1 v' hv') (mem_filter.1 (mem_coe.1 hv)).2.1
    rw [card_univ] at h2
    have h5 : (d + 2) * U.card ≤ (d + 2) * (C * m) := Nat.mul_le_mul_left _ hbig.le
    have h6 : (d + 2) * U.card = U.card + (d + 1) * U.card := by ring
    omega
  have hU' : ∀ v ∉ U, d + 2 ≤ degIn G univ v := by
    intro v hv
    refine (hel v hv).trans ?_
    have h1 : (𝒟.filter fun D => ∃ u ∈ D, G.Adj v u).card ≤ degIn G U v := by
      have h4 : ∀ D ∈ 𝒟.filter fun D => ∃ u ∈ D, G.Adj v u, ∃ u ∈ D, G.Adj v u :=
        fun D hD => (mem_filter.1 hD).2
      choose! f hf1 hf2 using h4
      refine card_le_card_of_injOn f (fun D hD => ?_) fun D hD D' hD' h => ?_
      · exact mem_coe.2 (mem_filter.2 ⟨hU ▸ mem_biUnion.2 ⟨D, (mem_filter.1 hD).1, hf1 D hD⟩,
          hf2 D hD⟩)
      · by_contra hne
        exact disjoint_left.1 (hF.disj D (mem_filter.1 hD).1 D' (mem_filter.1 hD').1 hne)
          (hf1 D hD) (h ▸ hf1 D' hD')
    have h2 : degIn G U v + degIn G Uᶜ v = degIn G univ v := by
      unfold degIn
      rw [← card_union_of_disjoint, ← filter_union, union_compl]
      exact disjoint_filter_filter disjoint_compl_right
    omega
  obtain ⟨S, hS, hSc⟩ := exists_core_of_sparse G d U hdeg hU' hV hhalf
  rw [← hnV, ← hq₀] at hSc
  have hSn : S.card ≤ n := hnV ▸ card_le_univ S
  refine finish S hS ⟨n - S.card, q₀, by omega, ?_, by omega⟩
  rw [Nat.mul_sub]
  omega

-- **Main lemma**: a linear saving for large `n`.
open Classical in
private theorem exists_core_linear (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      d * (n - d) + d.choose 2 + 1 < G.edgeFinset.card →
        ∃ S : Finset (Fin n), IsCore G (d + 1) S ∧ (S.card : ℝ) ≤ (1 - c) * n := by
  obtain ⟨q, hq, h⟩ := exists_core_of_minDegree.{0} d hd
  refine ⟨1 / (2 * q), by positivity, 2 * q + d, fun n hn G hG => ?_⟩
  have done : ∀ S : Finset (Fin n), IsCore G (d + 1) S → 2 * q * S.card + n ≤ 2 * q * n →
      ∃ S : Finset (Fin n), IsCore G (d + 1) S ∧ (S.card : ℝ) ≤ (1 - 1 / (2 * q)) * n := by
    intro S hS hSn
    refine ⟨S, hS, ?_⟩
    have h1 : (2 * q * S.card + n : ℝ) ≤ 2 * q * n := by exact_mod_cast hSn
    have h2 : (0 : ℝ) < 2 * q := by positivity
    have h3 : (1 - 1 / (2 * q : ℝ)) * n = (2 * q * n - n) / (2 * q) := by field_simp
    rw [h3, le_div_iff₀ h2]
    linarith
  obtain ⟨S, -, hS, hSd, hSe⟩ := exists_core_subset G d 1 univ (by simp; omega) (by
    rw [edgesIn_univ, card_univ, Fintype.card_fin]; exact hG)
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  by_cases hhalf : 2 * S.card ≤ n
  · refine done S hS ?_
    have : 2 * q * S.card + n ≤ q * n + n := by nlinarith
    nlinarith
  · push Not at hhalf
    have hc : Fintype.card (S : Set (Fin n)) = S.card := by simp
    obtain ⟨S', hS', hc'⟩ := h (S : Set (Fin n)) (G.induce (S : Set (Fin n))) (by omega) (by
      intro v
      rw [degIn_induce]
      have h1 : (univ : Finset (S : Set (Fin n))).map (Function.Embedding.subtype _) = S := by
        ext x
        simp
      rw [h1]
      exact hS.2 v v.2) (by
      rw [hc]
      refine hSe.trans_eq ?_
      rw [← card_edgeFinset_induce]
      congr!)
    rw [hc] at hc'
    refine done (S'.map (Function.Embedding.subtype _)) ⟨hS'.1.map, fun v hv => ?_⟩ ?_
    · obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
      have := hS'.2 w hw
      rwa [degIn_induce] at this
    · rw [card_map]
      nlinarith

-- The bounded cases and the asymptotic lemma give one constant for all `n`.
open Classical in
private theorem exists_core_all (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, d ≤ n → ∀ G : SimpleGraph (Fin n),
      d * (n - d) + d.choose 2 + 1 < G.edgeFinset.card →
        ∃ S : Finset (Fin n), IsCore G (d + 1) S ∧ (S.card : ℝ) ≤ (1 - c) * n := by
  obtain ⟨c, hc, N, hN⟩ := exists_core_linear d hd
  refine ⟨min c (1 / (N + 1)), lt_min hc (by positivity), fun n hn G hG => ?_⟩
  rcases le_or_gt N n with h | h
  · obtain ⟨S, hS, hle⟩ := hN n h G hG
    refine ⟨S, hS, hle.trans ?_⟩
    have := min_le_left c (1 / ((N : ℝ) + 1))
    gcongr
  · have hdn : d < n := by
      rcases hn.lt_or_eq with h' | rfl
      · exact h'
      · have := card_edgesIn_le G univ
        rw [edgesIn_univ, card_univ, Fintype.card_fin] at this
        omega
    obtain ⟨S, hS, hlt⟩ := exists_core_ne_univ G d (by simpa using hdn) (by simpa using hG)
    refine ⟨S, hS, ?_⟩
    rw [Fintype.card_fin] at hlt
    have h1 : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    have h2 : (n : ℝ) ≤ N + 1 := by exact_mod_cast (by omega : n ≤ N + 1)
    have h3 := min_le_right c (1 / ((N : ℝ) + 1))
    have h4 : min c (1 / ((N : ℝ) + 1)) * n ≤ 1 := by
      calc min c (1 / ((N : ℝ) + 1)) * n ≤ 1 / ((N : ℝ) + 1) * (N + 1) := by gcongr
        _ = 1 := by field_simp
    linarith

end Graph

/--
Resolved true: Sauermann proved the conjecture of Erdős, Faudree, Rousseau and Schelp: every graph
on `n ≥ k - 1` vertices with at least `(k - 1)(n - k + 2) + C(k - 2, 2) + 1` edges has a subgraph on
at most `(1 - c_k) n` vertices with minimum degree at least `k`, with `c_k ≫ 1 / k³`;
erdosproblems.com/814 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#814, https://www.erdosproblems.com/814 (status PROVED); resolution: L. Sauermann, A proof of a
conjecture of Erdős, Faudree, Rousseau and Schelp on subgraphs of minimum degree k, J. Combin.
Theory Ser. B (2019), 36-75, arXiv:1705.09979, Conjecture 1.2, proved through Theorem 1.3: for every
k ≥ 2 there is ε_k > 0 such that each graph on n ≥ k - 1 vertices with (k - 1)(n - k + 2) + C(k - 2,
2) + 1 edges contains a subgraph on at most (1 - ε_k) n vertices with minimum degree at least k,
with ε_k > 1/(10^4 k³), https://arxiv.org/abs/1705.09979.
-/
public theorem smallMinDegreeSubgraph_holds : smallMinDegreeSubgraph := by
  classical
  intro k hk
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨c, hc, h⟩ := exists_core_all (e + 1) (by omega)
  refine ⟨c, hc, fun n hn G hG => ?_⟩
  obtain ⟨S, ⟨hne, hdeg⟩, hle⟩ := h n (by omega) G (by
    have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show e + 1 ≤ n by omega)
    rw [h1, show 2 + e - 1 = e + 1 by omega, show e + 1 + m + 2 - (2 + e) = m + 1 by omega,
      show 2 + e - 2 = e by omega, Nat.mul_succ] at hG
    rw [show e + 1 + m - (e + 1) = m by omega, show (e + 1).choose 2 = e + e.choose 2 by
      rw [Nat.choose_succ_succ' e 1, Nat.choose_one_right]]
    omega)
  refine ⟨S, hne, hle, fun v hv => ?_⟩
  have h2 := hdeg v hv
  rw [degIn] at h2
  exact (show 2 + e = e + 1 + 1 by omega) ▸ h2

end MathlibExt.GraphTheory.SmallMinDegreeSubgraphErdosProblem814Wanted
