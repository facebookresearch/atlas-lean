/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity


/-!
# Subquadratic size Ramsey numbers of cycles (Erdős Problem 720 (c))

We prove `cycleSizeRamseySubquadratic_holds`: for every `ε > 0` and all large `n`, some graph on
`Fin N` with at most `ε n²` edges has a monochromatic `C_n` in every red/blue colouring of its
edges. The host graphs constructed here have `O(n)` edges.

The proof follows the strategy of Javadi, Khoeini, Omidi and Pokrovskiy, which avoids the
regularity lemma.

* Host graph (`exists_joined_graph`). A counting argument, in which each of the `c n` vertices
  chooses `D` neighbours (`c = 2 ^ 16`, `D = c (2 c + 1)`), gives a graph `H` on `Fin (c n)` with
  at most `c n D` edges in which any two disjoint vertex sets of size at least `n` are joined by an
  edge.
* Exact paths (`tree_lemma`). Suppose every set `U` of size between `m` and `3 m` in a vertex set
  `V₀` has at least `Λ` neighbours in `V₀`, for `Λ` large. Deleting fewer than `m` vertices makes
  every nonempty set of at most `2 m` vertices expand by a factor of `3`, and an extendability
  argument in the style of Friedman and Pippenger then embeds two complete binary trees of depth
  `t`, where `m ≤ 2 ^ t`, whose roots are joined by a path of length `p`. This gives disjoint sets
  `A` and `B` of size at least `m` such that any `a ∈ A` and `b ∈ B` are joined by a path of
  length exactly `2 t + p`.
* Two levels (`levelA`, `levelB`, `ramsey_main`). Either any two disjoint `M`-sets of a vertex
  set are joined by a red edge, and then a red path of length `n - 1` between `A` and `B` closes
  to a red `C_n`, or two disjoint `M`-sets have no red edge between them. Applying this twice
  gives three disjoint sets `P₁`, `P₂`, `P₃` with no red edge between any two of them, so every
  edge of the host graph between them is blue. A blue path of length `n - 2` inside `P₁ ∪ P₂`,
  whose ends have a common blue neighbour in `P₃`, closes to a blue `C_n`.

## References

- T. F. Bloom, Erdős Problems, Problem #720, https://www.erdosproblems.com/720.
- J. Beck, On size Ramsey number of paths, trees, and circuits. I, J. Graph Theory 7 (1983),
  115–129, https://doi.org/10.1002/jgt.3190070115.
- R. Javadi, F. Khoeini, G. R. Omidi and A. Pokrovskiy, On the size-Ramsey number of cycles,
  arXiv:1701.07348.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.SizeRamseyPathsCyclesErdosProblem720Wanted

section Helpers

open Finset SimpleGraph

variable {α : Type*} [DecidableEq α]

section Ext
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The neighbours of `U` inside `V` that lie outside `U`. -/
private def nb (V U : Finset α) : Finset α := (V \ U).filter fun x => ∃ u ∈ U, G.Adj u x

private lemma mem_nb {V U : Finset α} {x : α} :
    x ∈ nb G V U ↔ x ∈ V ∧ x ∉ U ∧ ∃ u ∈ U, G.Adj u x := by
  simp [nb, and_assoc]

/-- The excess of `U` over the extendability bound for a partial embedding with vertex set `VS`
and degree function `deg`: the number of neighbours of `U` in `V` outside `VS`, plus the degrees
of the vertices of `U ∩ VS`, minus `2 |U| + |U ∩ VS|`. -/
private def fval (V VS : Finset α) (deg : α → ℕ) (U : Finset α) : ℤ :=
  ((nb G V U \ VS).card : ℤ) + ∑ u ∈ U ∩ VS, (deg u : ℤ) - 2 * U.card - (U ∩ VS).card

/-- The partial embedding `(VS, deg)` is extendable (for maximum degree `3`): every set of at
most `2 m` vertices of `V` has nonnegative excess. -/
private def Ext (V : Finset α) (m : ℕ) (VS : Finset α) (deg : α → ℕ) : Prop :=
  ∀ U ⊆ V, U.card ≤ 2 * m → 0 ≤ fval G V VS deg U

/-- The number of outside neighbours is submodular. -/
private lemma card_nb_submod (V VS A B : Finset α) :
    (nb G V (A ∪ B) \ VS).card + (nb G V (A ∩ B) \ VS).card ≤
      (nb G V A \ VS).card + (nb G V B \ VS).card := by
  have h1 : (nb G V (A ∪ B) \ VS) ∪ (nb G V (A ∩ B) \ VS) ⊆
      (nb G V A \ VS) ∪ (nb G V B \ VS) := by
    intro x hx
    simp only [mem_union, mem_sdiff, mem_nb, mem_inter] at hx ⊢
    rcases hx with ⟨⟨hV, hU, u, hu, hadj⟩, hS⟩ | ⟨⟨hV, hU, u, hu, hadj⟩, hS⟩
    · rcases hu with hu | hu
      · exact Or.inl ⟨⟨hV, fun h => hU (Or.inl h), u, hu, hadj⟩, hS⟩
      · exact Or.inr ⟨⟨hV, fun h => hU (Or.inr h), u, hu, hadj⟩, hS⟩
    · by_cases hA : x ∈ A
      · exact Or.inr ⟨⟨hV, fun hB => hU ⟨hA, hB⟩, u, hu.2, hadj⟩, hS⟩
      · exact Or.inl ⟨⟨hV, hA, u, hu.1, hadj⟩, hS⟩
  have h2 : (nb G V (A ∪ B) \ VS) ∩ (nb G V (A ∩ B) \ VS) ⊆
      (nb G V A \ VS) ∩ (nb G V B \ VS) := by
    intro x hx
    simp only [mem_union, mem_sdiff, mem_nb, mem_inter] at hx ⊢
    obtain ⟨⟨⟨hV, hU, -⟩, hS⟩, ⟨⟨-, -, u, hu, hadj⟩, -⟩⟩ := hx
    exact ⟨⟨⟨hV, fun h => hU (Or.inl h), u, hu.1, hadj⟩, hS⟩,
      ⟨⟨hV, fun h => hU (Or.inr h), u, hu.2, hadj⟩, hS⟩⟩
  have := card_union_add_card_inter (nb G V (A ∪ B) \ VS) (nb G V (A ∩ B) \ VS)
  have := card_union_add_card_inter (nb G V A \ VS) (nb G V B \ VS)
  have := card_le_card h1
  have := card_le_card h2
  omega

/-- The excess is submodular. -/
private lemma fval_submod (V VS : Finset α) (deg : α → ℕ) (A B : Finset α) :
    fval G V VS deg (A ∪ B) + fval G V VS deg (A ∩ B) ≤
      fval G V VS deg A + fval G V VS deg B := by
  have h1 := card_nb_submod G V VS A B
  have e : (A ∩ B) ∩ VS = (A ∩ VS) ∩ (B ∩ VS) := by
    ext x; simp only [mem_inter]; tauto
  have h2 : ∑ u ∈ (A ∪ B) ∩ VS, (deg u : ℤ) + ∑ u ∈ (A ∩ B) ∩ VS, (deg u : ℤ) =
      ∑ u ∈ A ∩ VS, (deg u : ℤ) + ∑ u ∈ B ∩ VS, (deg u : ℤ) := by
    rw [union_inter_distrib_right, e]
    exact sum_union_inter
  have h3 := card_union_add_card_inter A B
  have h4 : ((A ∪ B) ∩ VS).card + ((A ∩ B) ∩ VS).card = (A ∩ VS).card + (B ∩ VS).card := by
    rw [union_inter_distrib_right, e]
    exact card_union_add_card_inter _ _
  unfold fval
  zify at h1 h3 h4
  linarith

/-- Sets of size between `m` and `2 m` with many neighbours have positive excess. -/
private lemma fval_pos_of_big {V VS : Finset α} {deg : α → ℕ} {m : ℕ}
    (hbig : ∀ U ⊆ V, m ≤ U.card → U.card ≤ 2 * m → VS.card + 6 * m + 1 ≤ (nb G V U).card)
    {U : Finset α} (hU : U ⊆ V) (h1 : m ≤ U.card) (h2 : U.card ≤ 2 * m) :
    0 < fval G V VS deg U := by
  have h0 := hbig U hU h1 h2
  have h3 : (nb G V U).card ≤ (nb G V U \ VS).card + VS.card := card_le_card_sdiff_add_card
  have h4 : (U ∩ VS).card ≤ U.card := card_le_card inter_subset_left
  have h5 : (0 : ℤ) ≤ ∑ u ∈ U ∩ VS, (deg u : ℤ) := sum_nonneg (fun _ _ => by positivity)
  unfold fval
  zify at h0 h3 h4
  linarith

/-- One extension step, for `1 ≤ m` and an extendable `(VS, deg)` with `VS ⊆ V` such that every
set of size between `m` and `2 m` has at least `|VS| + 6 m + 1` neighbours in `V`: a vertex
`s ∈ VS` with `deg s ≤ 2` has a neighbour `y ∈ V \ VS` such that adding `y` as a leaf at `s`
keeps the embedding extendable. The proof takes the union of the sets of excess zero avoiding
`s` and shows that `s` has a neighbour outside that union and its neighbourhood. -/
private lemma extend {V : Finset α} {m : ℕ} (hm : 1 ≤ m) {VS : Finset α} {deg : α → ℕ}
    (hext : Ext G V m VS deg) (hVS : VS ⊆ V)
    (hbig : ∀ U ⊆ V, m ≤ U.card → U.card ≤ 2 * m → VS.card + 6 * m + 1 ≤ (nb G V U).card)
    {s : α} (hs : s ∈ VS) (hds : deg s ≤ 2) :
    ∃ y ∈ V, y ∉ VS ∧ G.Adj s y ∧
      Ext G V m (insert y VS) (Function.update (Function.update deg s (deg s + 1)) y 1) := by
  set f := fval G V VS deg with hf
  set 𝒲 := (V.powerset).filter (fun U => U.card ≤ 2 * m ∧ f U = 0 ∧ s ∉ U) with h𝒲
  have hcrit : ∀ U ∈ 𝒲, U ⊆ V ∧ U.card < m ∧ f U = 0 ∧ s ∉ U := by
    intro U hU
    simp only [𝒲, mem_filter, mem_powerset] at hU
    refine ⟨hU.1, ?_, hU.2.2.1, hU.2.2.2⟩
    by_contra h
    push Not at h
    have := fval_pos_of_big G (deg := deg) hbig hU.1 h hU.2.1
    rw [← hf] at this
    linarith [hU.2.2.1]
  set W := 𝒲.sup id with hWdef
  have hW : W ⊆ V ∧ W.card < m ∧ f W = 0 ∧ s ∉ W := by
    apply Finset.sup_induction (p := fun U => U ⊆ V ∧ U.card < m ∧ f U = 0 ∧ s ∉ U)
    · refine ⟨empty_subset _, by simp; omega, ?_, notMem_empty _⟩
      simp [f, fval, nb]
    · rintro A ⟨hAV, hAc, hAf, hAs⟩ B ⟨hBV, hBc, hBf, hBs⟩
      have hsub := fval_submod G V VS deg A B
      have hU : (A ∪ B).card ≤ 2 * m := by have := card_union_le A B; omega
      have h1 := hext (A ∪ B) (union_subset hAV hBV) hU
      have h2 := hext (A ∩ B) (inter_subset_left.trans hAV)
        (by have := card_le_card (inter_subset_left : A ∩ B ⊆ A); omega)
      have hfAB : f (A ∪ B) = 0 := by
        rw [hf] at hAf hBf ⊢; linarith
      refine ⟨union_subset hAV hBV, ?_, hfAB, ?_⟩
      · by_contra h; push Not at h
        have := fval_pos_of_big G (deg := deg) hbig (union_subset hAV hBV) h hU
        rw [← hf] at this
        linarith
      · simp [hAs, hBs]
    · intro U hU; exact hcrit U hU
  have hsV : s ∈ V := hVS hs
  have hy : ∃ y ∈ V, y ∉ VS ∧ G.Adj s y ∧ y ∉ W ∧ y ∉ nb G V W := by
    by_contra hcon
    push Not at hcon
    have hW'V : insert s W ⊆ V := insert_subset hsV hW.1
    have hcW : (insert s W).card = W.card + 1 := card_insert_of_notMem hW.2.2.2
    have hW'c : (insert s W).card ≤ 2 * m := by omega
    have h := hext _ hW'V hW'c
    have hsub : nb G V (insert s W) \ VS ⊆ nb G V W \ VS := by
      intro x hx
      simp only [mem_sdiff, mem_nb, mem_insert] at hx ⊢
      obtain ⟨⟨hxV, hxW, u, hu, hadj⟩, hxS⟩ := hx
      push Not at hxW
      refine ⟨?_, hxS⟩
      rcases hu with rfl | hu
      · exact (mem_nb G).1 (hcon x hxV hxS hadj hxW.2)
      · exact ⟨hxV, hxW.2, u, hu, hadj⟩
    have hsum : ∑ u ∈ insert s W ∩ VS, (deg u : ℤ) = deg s + ∑ u ∈ W ∩ VS, (deg u : ℤ) := by
      rw [insert_inter_of_mem hs, sum_insert (by simp [hW.2.2.2])]
    have hcard : (insert s W ∩ VS).card = (W ∩ VS).card + 1 := by
      rw [insert_inter_of_mem hs, card_insert_of_notMem (by simp [hW.2.2.2])]
    have h5 := card_le_card hsub
    have hfW := hW.2.2.1
    simp only [f, fval] at h hfW
    rw [hsum, hcard, hcW] at h
    zify at h5
    push_cast at h
    linarith
  obtain ⟨y, hyV, hyS, hadj, hyW, hynb⟩ := hy
  refine ⟨y, hyV, hyS, hadj, ?_⟩
  intro U hUV hUc
  have hsum : ∑ u ∈ U ∩ VS,
      ((Function.update (Function.update deg s (deg s + 1)) y 1 u : ℕ) : ℤ) =
      ∑ u ∈ U ∩ VS, (deg u : ℤ) + (if s ∈ U then 1 else 0) := by
    have : ∀ u ∈ U ∩ VS, ((Function.update (Function.update deg s (deg s + 1)) y 1 u : ℕ) : ℤ)
        = deg u + (if u = s then 1 else 0) := by
      intro u hu
      have huy : u ≠ y := fun h => hyS (h ▸ (mem_inter.1 hu).2)
      simp only [Function.update_apply, huy, ite_false]
      split_ifs with h <;> simp [h]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq']
    simp [hs]
  have key : fval G V (insert y VS) (Function.update (Function.update deg s (deg s + 1)) y 1) U
      = f U - (if y ∈ nb G V U then 1 else 0) + (if s ∈ U then 1 else 0) := by
    simp only [f, fval]
    rw [sdiff_insert]
    by_cases hyU : y ∈ U
    · have hyN : y ∉ nb G V U := fun h => ((mem_nb G).1 h).2.1 hyU
      rw [inter_insert_of_mem hyU, sum_insert (by simp [hyS]),
        card_insert_of_notMem (by simp [hyS]), erase_eq_of_notMem (by simp [hyN]), hsum]
      simp only [Function.update_self, hyN, ite_false]
      push_cast
      ring
    · rw [inter_insert_of_notMem hyU, hsum]
      by_cases hyN : y ∈ nb G V U
      · have := card_erase_add_one (s := nb G V U \ VS) (a := y) (by simp [hyN, hyS])
        simp only [hyN, ite_true]
        zify at this
        linarith
      · rw [erase_eq_of_notMem (by simp [hyN])]
        simp only [hyN, ite_false]
        ring
  have hfU := hext U hUV hUc
  rw [key]
  by_cases hsU : s ∈ U
  · simp only [hsU, ite_true]
    split_ifs <;> linarith
  · by_cases hyN : y ∈ nb G V U
    · rcases (lt_or_eq_of_le hfU) with hlt | heq
      · simp only [hsU, hyN, ite_true, ite_false]; linarith
      · exfalso
        have hU𝒲 : U ∈ 𝒲 := by
          simp only [𝒲, mem_filter, mem_powerset]
          exact ⟨hUV, hUc, heq.symm, hsU⟩
        have hUW : U ⊆ W := le_sup (f := id) hU𝒲
        obtain ⟨hyV', hyU, u, hu, hadj'⟩ := (mem_nb G).1 hyN
        exact hynb ((mem_nb G).2 ⟨hyV', hyW, u, hUW hu, hadj'⟩)
    · simp only [hsU, hyN, ite_false]; linarith

/-- A single vertex is extendable when every small nonempty set expands by a factor `3`. -/
private lemma ext_single {V : Finset α} {m : ℕ}
    (hexp : ∀ U ⊆ V, U.Nonempty → U.card ≤ 2 * m → 3 * U.card ≤ (nb G V U).card) (r : α) :
    Ext G V m {r} (fun _ => 0) := by
  intro U hUV hUc
  unfold fval
  simp only [Nat.cast_zero, sum_const_zero, add_zero]
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  have h3 := hexp U hUV hne hUc
  by_cases hr : r ∈ U
  · have e1 : U ∩ {r} = {r} := by
      ext x; simp only [mem_inter, mem_singleton]; constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hr, rfl⟩
    have e2 : nb G V U \ {r} = nb G V U := by
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem]
      exact fun h => ((mem_nb G).1 h).2.1 hr
    rw [e1, e2]
    simp only [card_singleton, Nat.cast_one]
    have := hne.card_pos
    zify at h3 this
    linarith
  · have e1 : U ∩ {r} = ∅ := by
      ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro h rfl; exact hr h
    have h4 := card_le_card_sdiff_add_card (s := nb G V U) (t := {r})
    have h5 := hne.card_pos
    rw [e1]
    simp only [card_singleton, card_empty, Nat.cast_zero, sub_zero] at h4 ⊢
    zify at h3 h4 h5
    linarith

/-- Let `1 ≤ m` and `9 m ≤ Λ`, and suppose every set of size between `m` and `3 m` in `V0` has
at least `Λ` neighbours in `V0`. Deleting a largest set `D` with `|D| < m` and at most `3 |D|`
neighbours leaves a vertex set in which every nonempty set of at most `2 m` vertices has at least
three times as many neighbours. -/
private lemma clean {V0 : Finset α} {m Λ : ℕ} (hm : 1 ≤ m) (hΛ : 9 * m ≤ Λ)
    (hE : ∀ U ⊆ V0, m ≤ U.card → U.card ≤ 3 * m → Λ ≤ (nb G V0 U).card) :
    ∃ D ⊆ V0, D.card < m ∧
      (∀ U ⊆ V0 \ D, U.Nonempty → U.card ≤ 2 * m → 3 * U.card ≤ (nb G (V0 \ D) U).card) := by
  obtain ⟨D, hD, hmax⟩ := exists_max_image
    ((V0.powerset).filter (fun D => D.card < m ∧ (nb G V0 D).card ≤ 3 * D.card)) card
    ⟨∅, by
      simp only [mem_filter, mem_powerset, empty_subset, card_empty, true_and]
      exact ⟨by omega, by simp [nb]⟩⟩
  simp only [mem_filter, mem_powerset] at hD
  refine ⟨D, hD.1, hD.2.1, ?_⟩
  intro U hU hne hUc
  by_contra hlt
  push Not at hlt
  have hdisj : Disjoint D U := by
    rw [Finset.disjoint_left]; intro x hxD hxU; exact (mem_sdiff.1 (hU hxU)).2 hxD
  have hsub : nb G V0 (D ∪ U) ⊆ nb G V0 D ∪ nb G (V0 \ D) U := by
    intro x hx
    obtain ⟨hxV, hxDU, u, hu, hadj⟩ := (mem_nb G).1 hx
    simp only [mem_union, not_or] at hxDU
    rcases mem_union.1 hu with hu | hu
    · exact mem_union_left _ ((mem_nb G).2 ⟨hxV, hxDU.1, u, hu, hadj⟩)
    · exact mem_union_right _ ((mem_nb G).2 ⟨mem_sdiff.2 ⟨hxV, hxDU.1⟩, hxDU.2, u, hu, hadj⟩)
  have hc := card_le_card hsub
  have hc2 := card_union_le (nb G V0 D) (nb G (V0 \ D) U)
  have hcard : (D ∪ U).card = D.card + U.card := card_union_of_disjoint hdisj
  have hpos := hne.card_pos
  have hDUV : D ∪ U ⊆ V0 := union_subset hD.1 (hU.trans sdiff_subset)
  have hD3 := hD.2.2
  by_cases hsmall : (D ∪ U).card < m
  · have := hmax (D ∪ U) (by simp only [mem_filter, mem_powerset]; exact ⟨hDUV, hsmall, by omega⟩)
    omega
  · push Not at hsmall
    have := hE (D ∪ U) hDUV hsmall (by omega)
    omega

/-- Grow a path of length `p` from a vertex `ρ` of degree `0`, keeping extendability. -/
private lemma grow_path {V : Finset α} {m Λ : ℕ} (hm : 1 ≤ m)
    (hE : ∀ U ⊆ V, m ≤ U.card → U.card ≤ 2 * m → Λ ≤ (nb G V U).card) :
    ∀ (p : ℕ) (VS : Finset α) (deg : α → ℕ) (ρ : α), Ext G V m VS deg → VS ⊆ V → ρ ∈ VS →
      deg ρ = 0 → VS.card + p + 6 * m + 1 ≤ Λ →
      ∃ (VS' : Finset α) (deg' : α → ℕ) (e : α) (w : G.Walk ρ e),
        Ext G V m VS' deg' ∧ VS ⊆ VS' ∧ VS' ⊆ V ∧ VS'.card = VS.card + p ∧
        w.IsPath ∧ w.length = p ∧ (∀ v ∈ w.support, v = ρ ∨ v ∈ VS' \ VS) ∧
        e ∈ VS' ∧ (p ≠ 0 → e ∉ VS) ∧ deg' e ≤ 1 ∧ deg' ρ ≤ 1 ∧ (p = 0 → deg' ρ = 0) ∧
        (∀ v ∈ VS, v ≠ ρ → deg' v = deg v) := by
  intro p
  induction p with
  | zero =>
    intro VS deg ρ hext hVS hρ hdρ _
    refine ⟨VS, deg, ρ, Walk.nil, hext, subset_refl _, hVS, rfl, Walk.IsPath.nil, rfl, ?_, hρ,
      fun h => absurd rfl h, by omega, by omega, fun _ => hdρ, fun _ _ _ => rfl⟩
    intro v hv
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact Or.inl hv
  | succ p ih =>
    intro VS deg ρ hext hVS hρ hdρ hbud
    obtain ⟨VS', deg', e, w, hext', hsub, hVS', hcard, hpath, hlen, hsupp, he, heVS, hde, hdρ',
      hdρ0, hold⟩ := ih VS deg ρ hext hVS hρ hdρ (by omega)
    have hbig : ∀ U ⊆ V, m ≤ U.card → U.card ≤ 2 * m → VS'.card + 6 * m + 1 ≤ (nb G V U).card :=
      fun U hU h1 h2 => le_trans (by omega) (hE U hU h1 h2)
    obtain ⟨y, hyV, hyS, hadj, hext''⟩ := extend G hm hext' hVS' hbig he (by omega)
    have hyVS : y ∉ VS := fun h => hyS (hsub h)
    refine ⟨insert y VS', Function.update (Function.update deg' e (deg' e + 1)) y 1, y,
      w.concat hadj, hext'', hsub.trans (subset_insert _ _), insert_subset hyV hVS',
      by rw [card_insert_of_notMem hyS]; omega, ?_, by simp [hlen], ?_, mem_insert_self _ _,
      fun _ => hyVS, by simp, ?_, fun h => absurd h (by omega), ?_⟩
    · rw [Walk.isPath_concat]
      refine ⟨hpath, fun hy => ?_⟩
      rcases hsupp y hy with rfl | hy'
      · exact hyS (hsub hρ)
      · exact hyS (mem_sdiff.1 hy').1
    · intro v hv
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · rcases hsupp v hv with h | h
        · exact Or.inl h
        · exact Or.inr (mem_sdiff.2 ⟨mem_insert_of_mem (mem_sdiff.1 h).1, (mem_sdiff.1 h).2⟩)
      · exact Or.inr (mem_sdiff.2 ⟨mem_insert_self _ _, hyVS⟩)
    · have hρy : ρ ≠ y := fun h => hyVS (h ▸ hρ)
      by_cases hρe : ρ = e
      · subst hρe
        have hp : p = 0 := by
          by_contra hp; exact heVS hp hρ
        simp [hρy, hdρ0 hp]
      · simp [hρy, hρe, hdρ']
    · intro v hv hvρ
      have hvy : v ≠ y := fun h => hyVS (h ▸ hv)
      have hve : v ≠ e := by
        rintro rfl
        rcases hsupp v (Walk.end_mem_support w) with h | h
        · exact hvρ h
        · exact (mem_sdiff.1 h).2 hv
      simp [hvy, hve, hold v hv hvρ]

/-- Grow a complete binary tree of depth `t` rooted at a vertex `ρ` of degree at most `1`,
keeping extendability. Its `2 ^ t` leaves `F` are joined to `ρ` by paths of length `t` through
new vertices. -/
private lemma grow_tree {V : Finset α} {m Λ : ℕ} (hm : 1 ≤ m)
    (hE : ∀ U ⊆ V, m ≤ U.card → U.card ≤ 2 * m → Λ ≤ (nb G V U).card) :
    ∀ (t : ℕ) (VS : Finset α) (deg : α → ℕ) (ρ : α), Ext G V m VS deg → VS ⊆ V → ρ ∈ VS →
      deg ρ ≤ 1 → VS.card + 2 ^ (t + 1) + 6 * m + 1 ≤ Λ →
      ∃ (VS' : Finset α) (deg' : α → ℕ) (F : Finset α),
        Ext G V m VS' deg' ∧ VS ⊆ VS' ∧ VS' ⊆ V ∧ VS'.card + 2 = VS.card + 2 ^ (t + 1) ∧
        F.card = 2 ^ t ∧ (∀ a ∈ F, (t = 0 ∧ a = ρ) ∨ a ∈ VS' \ VS) ∧
        (∀ a ∈ F, ∃ w : G.Walk ρ a, w.IsPath ∧ w.length = t ∧
          ∀ v ∈ w.support, v = ρ ∨ v ∈ VS' \ VS) ∧
        (∀ v ∈ VS, v ≠ ρ → deg' v = deg v) := by
  intro t
  induction t with
  | zero =>
    intro VS deg ρ hext hVS hρ _ _
    refine ⟨VS, deg, {ρ}, hext, subset_refl _, hVS, by simp, by simp, ?_, ?_, fun _ _ _ => rfl⟩
    · intro a ha; left; simpa using ha
    · intro a ha
      rw [mem_singleton] at ha
      subst ha
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun v hv => Or.inl (by simpa using hv)⟩
  | succ t ih =>
    intro VS deg ρ hext hVS hρ hdρ hbud
    have hpow : 2 ^ (t + 1 + 1) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
    have hpow1 : 2 ≤ 2 ^ (t + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig0 : ∀ U ⊆ V, m ≤ U.card → U.card ≤ 2 * m →
        VS.card + 6 * m + 1 ≤ (nb G V U).card :=
      fun U hU h1 h2 => le_trans (by omega) (hE U hU h1 h2)
    obtain ⟨c1, hc1V, hc1S, hadj1, hext1⟩ := extend G hm hext hVS hbig0 hρ (by omega)
    have hρc1 : ρ ≠ c1 := fun h => hc1S (h ▸ hρ)
    have hd1ρ : Function.update (Function.update deg ρ (deg ρ + 1)) c1 1 ρ = deg ρ + 1 := by
      simp [hρc1]
    have hd1c1 : Function.update (Function.update deg ρ (deg ρ + 1)) c1 1 c1 = 1 := by simp
    have hd1o : ∀ v, v ≠ ρ → v ≠ c1 →
        Function.update (Function.update deg ρ (deg ρ + 1)) c1 1 v = deg v := by
      intro v h1 h2; simp [h1, h2]
    generalize Function.update (Function.update deg ρ (deg ρ + 1)) c1 1 = deg1 at *
    have hbig1 : ∀ U ⊆ V, m ≤ U.card → U.card ≤ 2 * m →
        (insert c1 VS).card + 6 * m + 1 ≤ (nb G V U).card :=
      fun U hU h1 h2 => le_trans (by rw [card_insert_of_notMem hc1S]; omega) (hE U hU h1 h2)
    obtain ⟨c2, hc2V, hc2S, hadj2, hext2⟩ := extend G hm hext1 (insert_subset hc1V hVS) hbig1
      (mem_insert_of_mem hρ) (by omega)
    have hc2c1 : c2 ≠ c1 := fun h => hc2S (h ▸ mem_insert_self _ _)
    have hρc2 : ρ ≠ c2 := fun h => hc2S (h ▸ mem_insert_of_mem hρ)
    have hd2c1 : Function.update (Function.update deg1 ρ (deg1 ρ + 1)) c2 1 c1 = 1 := by
      simp [hc2c1.symm, hρc1.symm, hd1c1]
    have hd2c2 : Function.update (Function.update deg1 ρ (deg1 ρ + 1)) c2 1 c2 = 1 := by simp
    have hd2o : ∀ v, v ≠ ρ → v ≠ c2 →
        Function.update (Function.update deg1 ρ (deg1 ρ + 1)) c2 1 v = deg1 v := by
      intro v h1 h2; simp [h1, h2]
    generalize Function.update (Function.update deg1 ρ (deg1 ρ + 1)) c2 1 = deg2 at *
    have hcard2 : (insert c2 (insert c1 VS)).card = VS.card + 2 := by
      rw [card_insert_of_notMem hc2S, card_insert_of_notMem hc1S]
    have hVS2V : insert c2 (insert c1 VS) ⊆ V := insert_subset hc2V (insert_subset hc1V hVS)
    have hVSsub2 : VS ⊆ insert c2 (insert c1 VS) := (subset_insert _ _).trans (subset_insert _ _)
    have hc1VS2 : c1 ∈ insert c2 (insert c1 VS) := mem_insert_of_mem (mem_insert_self _ _)
    have hc2VS2 : c2 ∈ insert c2 (insert c1 VS) := mem_insert_self _ _
    obtain ⟨VS3, deg3, F1, hext3, hsub3, hVS3, hcard3, hF1c, hF1m, hF1w, hold3⟩ :=
      ih _ deg2 c1 hext2 hVS2V hc1VS2 (by omega) (by omega)
    have hd3c2 : deg3 c2 = 1 := by rw [hold3 c2 hc2VS2 hc2c1]; exact hd2c2
    obtain ⟨VS4, deg4, F2, hext4, hsub4, hVS4, hcard4, hF2c, hF2m, hF2w, hold4⟩ :=
      ih VS3 deg3 c2 hext3 hVS3 (hsub3 hc2VS2) (by omega) (by omega)
    have hc1new : c1 ∈ VS4 \ VS := mem_sdiff.2 ⟨hsub4 (hsub3 hc1VS2), hc1S⟩
    have hc2new : c2 ∈ VS4 \ VS :=
      mem_sdiff.2 ⟨hsub4 (hsub3 hc2VS2), fun h' => hc2S (mem_insert_of_mem h')⟩
    have hnew3 : ∀ x ∈ VS3 \ insert c2 (insert c1 VS), x ∈ VS4 \ VS := fun x h =>
      mem_sdiff.2 ⟨hsub4 (mem_sdiff.1 h).1, fun h' => (mem_sdiff.1 h).2 (hVSsub2 h')⟩
    have hnew4 : ∀ x ∈ VS4 \ VS3, x ∈ VS4 \ VS := fun x h =>
      mem_sdiff.2 ⟨(mem_sdiff.1 h).1, fun h' => (mem_sdiff.1 h).2 (hsub3 (hVSsub2 h'))⟩
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases hF1m a ha1 with ⟨-, h1⟩ | h1 <;> rcases hF2m a ha2 with ⟨-, h2⟩ | h2
      · exact hc2c1 (h2.symm.trans h1)
      · exact (mem_sdiff.1 h2).2 (h1 ▸ hsub3 hc1VS2)
      · exact (mem_sdiff.1 h1).2 (h2 ▸ hc2VS2)
      · exact (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
    refine ⟨VS4, deg4, F1 ∪ F2, hext4, hVSsub2.trans (hsub3.trans hsub4), hVS4, by omega,
      by rw [card_union_of_disjoint hdisj, hF1c, hF2c]; ring, ?_, ?_, ?_⟩
    · intro a ha
      right
      rcases mem_union.1 ha with ha | ha
      · rcases hF1m a ha with ⟨-, h⟩ | h
        · exact h ▸ hc1new
        · exact hnew3 a h
      · rcases hF2m a ha with ⟨-, h⟩ | h
        · exact h ▸ hc2new
        · exact hnew4 a h
    · intro a ha
      rcases mem_union.1 ha with ha | ha
      · obtain ⟨w, hw, hlen, hsupp⟩ := hF1w a ha
        refine ⟨Walk.cons hadj1 w, ?_, by simp [hlen], ?_⟩
        · rw [Walk.cons_isPath_iff]
          refine ⟨hw, fun hρw => ?_⟩
          rcases hsupp ρ hρw with h | h
          · exact hρc1 h
          · exact (mem_sdiff.1 h).2 (hVSsub2 hρ)
        · intro v hv
          rw [Walk.support_cons, List.mem_cons] at hv
          rcases hv with h | hv
          · exact Or.inl h
          · right
            rcases hsupp v hv with h | h
            · exact h ▸ hc1new
            · exact hnew3 v h
      · obtain ⟨w, hw, hlen, hsupp⟩ := hF2w a ha
        refine ⟨Walk.cons hadj2 w, ?_, by simp [hlen], ?_⟩
        · rw [Walk.cons_isPath_iff]
          refine ⟨hw, fun hρw => ?_⟩
          rcases hsupp ρ hρw with h | h
          · exact hρc2 h
          · exact (mem_sdiff.1 h).2 (hsub3 (hVSsub2 hρ))
        · intro v hv
          rw [Walk.support_cons, List.mem_cons] at hv
          rcases hv with h | hv
          · exact Or.inl h
          · right
            rcases hsupp v hv with h | h
            · exact h ▸ hc2new
            · exact hnew4 v h
    · intro v hv hvρ
      have hvc1 : v ≠ c1 := fun h => hc1S (h ▸ hv)
      have hvc2 : v ≠ c2 := fun h => hc2S (h ▸ mem_insert_of_mem hv)
      rw [hold4 v (hsub3 (hVSsub2 hv)) hvc2, hold3 v (hVSsub2 hv) hvc1, hd2o v hvρ hvc2,
        hd1o v hvρ hvc1]

/-- Exact paths between two large sets. Let `1 ≤ m`, `m + 1 ≤ |V0|`, `m ≤ 2 ^ t`, `1 ≤ p`,
`9 m ≤ Λ` and `p + 2 ^ (t + 1) + 2 ^ (t + 1) + 7 m + 2 ≤ Λ`. If every set of size between `m`
and `3 m` in `V0` has at least `Λ` neighbours in `V0`, then there are disjoint `A, B ⊆ V0` of size
at least `m` such that any `a ∈ A` and `b ∈ B` are joined by a path of length `2 t + p` inside
`V0`. -/
private theorem tree_lemma {V0 : Finset α} {m Λ t p : ℕ} (hm : 1 ≤ m) (hmV : m + 1 ≤ V0.card)
    (hE : ∀ U ⊆ V0, m ≤ U.card → U.card ≤ 3 * m → Λ ≤ (nb G V0 U).card)
    (hΛ : 9 * m ≤ Λ) (ht : m ≤ 2 ^ t) (hp : 1 ≤ p)
    (hbud : p + 2 ^ (t + 1) + 2 ^ (t + 1) + 7 * m + 2 ≤ Λ) :
    ∃ A B : Finset α, Disjoint A B ∧ m ≤ A.card ∧ m ≤ B.card ∧ A ⊆ V0 ∧ B ⊆ V0 ∧
      ∀ a ∈ A, ∀ b ∈ B, ∃ w : G.Walk a b, w.IsPath ∧ w.length = 2 * t + p ∧
        ∀ v ∈ w.support, v ∈ V0 := by
  obtain ⟨D, hDV, hDc, hexp⟩ := clean G hm hΛ hE
  have hE1 : ∀ U ⊆ V0 \ D, m ≤ U.card → U.card ≤ 2 * m → Λ - m ≤ (nb G (V0 \ D) U).card := by
    intro U hU h1 h2
    have h0 := hE U (hU.trans sdiff_subset) h1 (by omega)
    have hsub : nb G V0 U \ D ⊆ nb G (V0 \ D) U := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      obtain ⟨hxV, hxU, u, hu, hadj⟩ := (mem_nb G).1 hx1
      exact (mem_nb G).2 ⟨mem_sdiff.2 ⟨hxV, hx2⟩, hxU, u, hu, hadj⟩
    have h3 := card_le_card hsub
    have h4 := card_le_card_sdiff_add_card (s := nb G V0 U) (t := D)
    omega
  have hV1card : 2 ≤ (V0 \ D).card := by
    have := card_le_card_sdiff_add_card (s := V0) (t := D); omega
  obtain ⟨r, hr⟩ : (V0 \ D).Nonempty := card_pos.1 (by omega)
  have hext0 : Ext G (V0 \ D) m {r} (fun _ => 0) := ext_single G hexp r
  obtain ⟨VS1, deg1, e, wp, hext1, hsub1, hVS1, hcard1, hwp, hlenp, hsuppp, he, heVS, hde, hdr,
    -, -⟩ := grow_path G hm hE1 p {r} (fun _ => 0) r hext0 (by simpa using hr)
      (mem_singleton_self r) rfl (by simp only [card_singleton]; omega)
  simp only [card_singleton] at hcard1
  have her : e ≠ r := fun h => heVS (by omega) (h ▸ mem_singleton_self r)
  obtain ⟨VS2, deg2, F2, hext2, hsub2, hVS2, hcard2, hF2c, hF2m, hF2w, hold2⟩ :=
    grow_tree G hm hE1 t VS1 deg1 e hext1 hVS1 he hde (by omega)
  have hrVS1 : r ∈ VS1 := hsub1 (mem_singleton_self r)
  have hdr2 : deg2 r ≤ 1 := by rw [hold2 r hrVS1 her.symm]; exact hdr
  obtain ⟨VS3, deg3, F1, hext3, hsub3, hVS3, hcard3, hF1c, hF1m, hF1w, -⟩ :=
    grow_tree G hm hE1 t VS2 deg2 r hext2 hVS2 (hsub2 hrVS1) hdr2 (by omega)
  have hV0 : ∀ x ∈ VS3, x ∈ V0 := fun x hx => sdiff_subset (hVS3 hx)
  have hrV0 : r ∈ V0 := sdiff_subset hr
  -- the vertices of the three pieces
  have mem1 : ∀ x ∈ F1, x ∈ V0 := by
    intro a ha
    rcases hF1m a ha with ⟨-, h⟩ | h
    · exact h ▸ hrV0
    · exact hV0 a (mem_sdiff.1 h).1
  have mem2 : ∀ x ∈ F2, x ∈ V0 := by
    intro a ha
    rcases hF2m a ha with ⟨-, h⟩ | h
    · exact h ▸ hV0 e (hsub3 (hsub2 he))
    · exact hV0 a (hsub3 (mem_sdiff.1 h).1)
  refine ⟨F1, F2, ?_, by omega, by omega, mem1, mem2, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases hF1m a ha1 with ⟨-, h1⟩ | h1 <;> rcases hF2m a ha2 with ⟨-, h2⟩ | h2
    · exact her (h2.symm.trans h1)
    · exact (mem_sdiff.1 h2).2 (h1 ▸ hrVS1)
    · exact (mem_sdiff.1 h1).2 (hsub2 (h2 ▸ he))
    · exact (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1
  intro a ha b hb
  obtain ⟨w1, hw1, hl1, hs1⟩ := hF1w a ha
  obtain ⟨w2, hw2, hl2, hs2⟩ := hF2w b hb
  have np := (Walk.isPath_def _).1 hwp
  have n2 := (Walk.isPath_def _).1 hw2
  rw [← Walk.cons_tail_support wp, List.nodup_cons] at np
  rw [← Walk.cons_tail_support w2, List.nodup_cons] at n2
  have mp : ∀ x ∈ wp.support.tail, x ∈ VS1 ∧ x ≠ r := by
    intro x hx
    refine ⟨?_, fun h => np.1 (h ▸ hx)⟩
    rcases hsuppp x (List.mem_of_mem_tail hx) with h | h
    · exact h ▸ hrVS1
    · exact (mem_sdiff.1 h).1
  have m2 : ∀ x ∈ w2.support.tail, x ∈ VS2 \ VS1 := by
    intro x hx
    rcases hs2 x (List.mem_of_mem_tail hx) with h | h
    · exact absurd (h ▸ hx) n2.1
    · exact h
  refine ⟨w1.reverse.append (wp.append w2), ?_, by simp [hl1, hl2, hlenp]; ring, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, Walk.support_reverse, Walk.support_append,
      List.tail_append_of_ne_nil (Walk.support_ne_nil _), List.nodup_append, List.nodup_append,
      List.nodup_reverse]
    refine ⟨(Walk.isPath_def _).1 hw1, ⟨np.2, n2.2, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      exact (mem_sdiff.1 (m2 y hy)).2 (hxy ▸ (mp x hx).1)
    · intro x hx y hy hxy
      rw [List.mem_reverse] at hx
      subst hxy
      rcases List.mem_append.1 hy with hy | hy
      · rcases hs1 x hx with h | h
        · exact (mp x hy).2 h
        · exact (mem_sdiff.1 h).2 (hsub2 (mp x hy).1)
      · rcases hs1 x hx with h | h
        · exact (mem_sdiff.1 (m2 x hy)).2 (h ▸ hrVS1)
        · exact (mem_sdiff.1 h).2 (mem_sdiff.1 (m2 x hy)).1
  · intro v hv
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv | hv
    · rcases hs1 v hv with h | h
      · exact h ▸ hrV0
      · exact hV0 v (mem_sdiff.1 h).1
    · rcases hsuppp v hv with h | h
      · exact h ▸ hrV0
      · exact hV0 v (hsub3 (hsub2 (mem_sdiff.1 h).1))
    · rcases hs2 v hv with h | h
      · exact h ▸ hV0 e (hsub3 (hsub2 he))
      · exact hV0 v (hsub3 (mem_sdiff.1 h).1)

end Ext

omit [DecidableEq α] in
/-- A path of length at least `2` does not use the edge between its ends. -/
private lemma edge_notMem_of_isPath {G : SimpleGraph α} {a b : α} (w : G.Walk a b) (hw : w.IsPath)
    (hl : 2 ≤ w.length) : s(b, a) ∉ w.edges := by
  cases w with
  | nil => simp at hl
  | cons h q =>
    rename_i v
    rw [Walk.cons_isPath_iff] at hw
    rw [Walk.edges_cons, List.mem_cons]
    rintro (h1 | h1)
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact G.irrefl h
      · have := (Walk.isPath_iff_nil.1 hw.1).length_eq_zero
        simp [this] at hl
    · exact hw.2 (q.snd_mem_support_of_mem_edges h1)

omit [DecidableEq α] in
/-- A path of length at least `2` and an edge between its ends give a cycle. -/
private lemma cycle_of_path {G : SimpleGraph α} {a b : α} (w : G.Walk a b) (hw : w.IsPath)
    (hl : 2 ≤ w.length) (h : G.Adj b a) : (cycleGraph (w.length + 1)).IsContained G := by
  rw [cycleGraph_isContained_iff (by omega)]
  exact ⟨b, Walk.cons h w, (Walk.cons_isCycle_iff w h).2 ⟨hw, edge_notMem_of_isPath w hw hl⟩,
    by simp⟩

/-- Any `k`-subset of `X` and any `k`-subset of `Y` are joined by an edge of `G`. -/
private def Joined (G : SimpleGraph α) (k : ℕ) (X Y : Finset α) : Prop :=
  ∀ U ⊆ X, ∀ U' ⊆ Y, k ≤ U.card → k ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', G.Adj u u'

omit [DecidableEq α] in
/-- Let `1 ≤ M`, `M ≤ 2 ^ t ≤ 2 M`, `2 t + 3 ≤ n` and `n + 28 M ≤ |W|`. If any two disjoint
`M`-subsets of `W` are joined by an edge of `G`, then `G` contains `C_n`. -/
private theorem levelA (G : SimpleGraph α) {W : Finset α} {M n t : ℕ} (hM : 1 ≤ M)
    (hjoin : ∀ U ⊆ W, ∀ U' ⊆ W, Disjoint U U' → M ≤ U.card → M ≤ U'.card →
      ∃ u ∈ U, ∃ u' ∈ U', G.Adj u u')
    (ht1 : M ≤ 2 ^ t) (ht2 : 2 ^ t ≤ 2 * M) (hn : 2 * t + 3 ≤ n) (hW : n + 28 * M ≤ W.card) :
    (cycleGraph n).IsContained G := by
  classical
  have hE : ∀ U ⊆ W, M ≤ U.card → U.card ≤ 3 * M → W.card - 4 * M ≤ (nb G W U).card := by
    intro U hU h1 h2
    have hrest : ((W \ U) \ nb G W U).card < M := by
      by_contra hc
      push Not at hc
      have hd : Disjoint U ((W \ U) \ nb G W U) := by
        rw [Finset.disjoint_left]; intro x hx hx'; exact (mem_sdiff.1 (mem_sdiff.1 hx').1).2 hx
      obtain ⟨u, hu, x, hx, hadj⟩ := hjoin U hU _ (sdiff_subset.trans sdiff_subset) hd h1 hc
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      exact hx2 ((mem_nb G).2 ⟨(mem_sdiff.1 hx1).1, (mem_sdiff.1 hx1).2, u, hu, hadj⟩)
    have hcov : W ⊆ U ∪ nb G W U ∪ ((W \ U) \ nb G W U) := by
      intro x hx
      by_cases h1 : x ∈ U
      · exact mem_union_left _ (mem_union_left _ h1)
      by_cases h2 : x ∈ nb G W U
      · exact mem_union_left _ (mem_union_right _ h2)
      exact mem_union_right _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx, h1⟩, h2⟩)
    have := card_le_card hcov
    have := card_union_le (U ∪ nb G W U) ((W \ U) \ nb G W U)
    have := card_union_le U (nb G W U)
    omega
  obtain ⟨A, B, hAB, hA, hB, hAW, hBW, hpath⟩ := tree_lemma G (t := t) (p := n - 1 - 2 * t) hM
    (by omega) hE (by omega) ht1 (by omega) (by rw [pow_succ]; omega)
  obtain ⟨a, ha, b, hb, hadj⟩ := hjoin A hAW B hBW hAB hA hB
  obtain ⟨w, hw, hlen, -⟩ := hpath a ha b hb
  have := cycle_of_path w hw (by omega) hadj.symm
  rwa [hlen, show 2 * t + (n - 1 - 2 * t) + 1 = n by omega] at this

/-- Let `1 ≤ k`, `2 k ≤ 2 ^ t ≤ 4 k`, `2 t + 4 ≤ n`, `n + 56 k ≤ |P1|`, `n + 56 k ≤ |P2|` and
`2 k ≤ |P3| + 1`, with `P1`, `P2` disjoint and `P1 ∪ P2` disjoint from `P3`. If `G` joins
`k`-subsets of `P1` and `P2`, and of `P1 ∪ P2` and `P3`, then `G` contains `C_n`: a path of
length `n - 2` inside `P1 ∪ P2` whose ends have a common neighbour in `P3`. -/
private theorem levelB (G : SimpleGraph α) {P1 P2 P3 : Finset α} {k n t : ℕ}
    (hk : 1 ≤ k) (h12 : Disjoint P1 P2) (h3 : Disjoint (P1 ∪ P2) P3)
    (hJ12 : Joined G k P1 P2) (hJ3 : Joined G k (P1 ∪ P2) P3)
    (ht1 : 2 * k ≤ 2 ^ t) (ht2 : 2 ^ t ≤ 4 * k) (hn : 2 * t + 4 ≤ n)
    (hP1 : n + 56 * k ≤ P1.card) (hP2 : n + 56 * k ≤ P2.card) (hP3 : 2 * k ≤ P3.card + 1) :
    (cycleGraph n).IsContained G := by
  classical
  have hE : ∀ U ⊆ P1 ∪ P2, 2 * k ≤ U.card → U.card ≤ 3 * (2 * k) →
      n + 49 * k ≤ (nb G (P1 ∪ P2) U).card := by
    intro U hU h1 h2
    have hsplit : (U ∩ P1).card + (U ∩ P2).card = U.card := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right h12))]
      congr 1
      ext x; simp only [mem_union, mem_inter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx; rcases mem_union.1 (hU hx) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    -- generic: if `X` has a large part of `U` then nb covers most of `Y`
    have key : ∀ X Y : Finset α, X ⊆ P1 ∪ P2 → Y ⊆ P1 ∪ P2 → Joined G k X Y →
        k ≤ (U ∩ X).card → Y.card ≤ U.card + (nb G (P1 ∪ P2) U).card + (k - 1) := by
      intro X Y hX hY hJ hUX
      have hrest : ((Y \ U) \ nb G (P1 ∪ P2) U).card < k := by
        by_contra hc
        push Not at hc
        obtain ⟨u, hu, x, hx, hadj⟩ := hJ (U ∩ X) inter_subset_right _
          (sdiff_subset.trans sdiff_subset) hUX hc
        obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        exact hx2 ((mem_nb G).2 ⟨hY (mem_sdiff.1 hx1).1, (mem_sdiff.1 hx1).2, u,
          (mem_inter.1 hu).1, hadj⟩)
      have hcov : Y ⊆ U ∪ nb G (P1 ∪ P2) U ∪ ((Y \ U) \ nb G (P1 ∪ P2) U) := by
        intro x hx
        by_cases h1 : x ∈ U
        · exact mem_union_left _ (mem_union_left _ h1)
        by_cases h2 : x ∈ nb G (P1 ∪ P2) U
        · exact mem_union_left _ (mem_union_right _ h2)
        exact mem_union_right _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx, h1⟩, h2⟩)
      have := card_le_card hcov
      have := card_union_le (U ∪ nb G (P1 ∪ P2) U) ((Y \ U) \ nb G (P1 ∪ P2) U)
      have := card_union_le U (nb G (P1 ∪ P2) U)
      omega
    by_cases hc : k ≤ (U ∩ P1).card
    · have := key P1 P2 subset_union_left subset_union_right hJ12 hc
      omega
    · have hJ21 : Joined G k P2 P1 := by
        intro V hV V' hV' h1 h2
        obtain ⟨u, hu, u', hu', h⟩ := hJ12 V' hV' V hV h2 h1
        exact ⟨u', hu', u, hu, h.symm⟩
      have := key P2 P1 subset_union_right subset_union_left hJ21 (by omega)
      omega
  have hV0 : P1.card ≤ (P1 ∪ P2).card := card_le_card subset_union_left
  obtain ⟨A, B, -, hA, hB, hAV, hBV, hpath⟩ := tree_lemma G (t := t) (p := n - 2 - 2 * t)
    (by omega : 1 ≤ 2 * k) (by omega) hE (by omega) ht1 (by omega) (by rw [pow_succ]; omega)
  -- common neighbour in `P3`
  have hNbig : ∀ X ⊆ P1 ∪ P2, 2 * k ≤ X.card →
      P3.card ≤ (P3.filter (fun z => ∃ x ∈ X, G.Adj x z)).card + (k - 1) := by
    intro X hX hXc
    have hrest : (P3 \ P3.filter (fun z => ∃ x ∈ X, G.Adj x z)).card < k := by
      by_contra hc
      push Not at hc
      obtain ⟨x, hx, z, hz, hadj⟩ := hJ3 X hX _ sdiff_subset (by omega) hc
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      exact hz2 (mem_filter.2 ⟨hz1, x, hx, hadj⟩)
    have := card_le_card_sdiff_add_card (s := P3) (t := P3.filter (fun z => ∃ x ∈ X, G.Adj x z))
    omega
  have hNA := hNbig A hAV hA
  have hNB := hNbig B hBV hB
  obtain ⟨z, hz⟩ : ((P3.filter (fun z => ∃ x ∈ A, G.Adj x z)) ∩
      (P3.filter (fun z => ∃ x ∈ B, G.Adj x z))).Nonempty := by
    rw [← card_pos]
    have h1 := card_union_add_card_inter (P3.filter (fun z => ∃ x ∈ A, G.Adj x z))
      (P3.filter (fun z => ∃ x ∈ B, G.Adj x z))
    have h2 := card_le_card (union_subset (filter_subset (fun z => ∃ x ∈ A, G.Adj x z) P3)
      (filter_subset (fun z => ∃ x ∈ B, G.Adj x z) P3))
    omega
  obtain ⟨hzA, hzB⟩ := mem_inter.1 hz
  obtain ⟨hzP3, a, ha, haz⟩ := mem_filter.1 hzA
  obtain ⟨-, b, hb, hbz⟩ := mem_filter.1 hzB
  obtain ⟨w, hw, hlen, hsupp⟩ := hpath a ha b hb
  have hzw : z ∉ w.support := fun h =>
    Finset.disjoint_left.1 h3 (hsupp z h) hzP3
  have hw' : (w.concat hbz).IsPath := (Walk.isPath_concat hbz).2 ⟨hw, hzw⟩
  have := cycle_of_path (w.concat hbz) hw' (by simp; omega) haz.symm
  rwa [Walk.length_concat, hlen, show 2 * t + (n - 2 - 2 * t) + 1 + 1 = n by omega] at this

/-- An exponential beats a linear bound from `y = 20` on. -/
private lemma pow_big : ∀ y, 20 ≤ y → 2 ^ 11 * (2 * y + 5) ≤ 2 ^ y := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ y hy ih => rw [pow_succ]; omega

/-- For `1 ≤ m`, `m ≤ 2 ^ 11 * n` and `44 ≤ n`, there is a depth `t` with
`m ≤ 2 ^ t ≤ 2 * m` and `2 * t + 4 ≤ n`. -/
private lemma exists_t (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ 2 ^ 11 * n) (hn : 44 ≤ n) :
    ∃ t, m ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * m ∧ 2 * t + 4 ≤ n := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog (by norm_num) m, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
    · rw [h0]; omega
    · have h1 : 1 < m := by
        by_contra h
        have : m = 1 := by omega
        subst this; simp at hpos
      have := Nat.pow_pred_clog_lt_self 2 h1
      calc 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
            rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
        _ ≤ 2 * m := by omega
  · have h2 : 2 ^ 11 * n ≤ 2 ^ 11 * (2 * ((n - 4) / 2) + 5) := Nat.mul_le_mul_left _ (by omega)
    have h1 : Nat.clog 2 m ≤ (n - 4) / 2 :=
      Nat.clog_le_of_le_pow (hmn.trans (h2.trans (pow_big _ (by omega))))
    omega

omit [DecidableEq α] in
/-- The Ramsey argument: let `44 ≤ n`. If any two disjoint sets of size at least `n` are joined
by an edge of `H` and `H` has at least `44717 n` vertices, then for every graph `R`, either `R` or
`H \ R` contains `C_n`. -/
private theorem ramsey_main [Fintype α] (H R : SimpleGraph α) {n : ℕ} (hn : 44 ≤ n)
    (hJ : ∀ U U' : Finset α, Disjoint U U' → n ≤ U.card → n ≤ U'.card →
      ∃ u ∈ U, ∃ u' ∈ U', H.Adj u u')
    (hcard : 44717 * n ≤ Fintype.card α) :
    (cycleGraph n).IsContained R ∨ (cycleGraph n).IsContained (H \ R) := by
  classical
  obtain ⟨t1, ht1, ht1', htn1⟩ := exists_t (1597 * n) n (by omega) (by omega) hn
  obtain ⟨t2, ht2, ht2', htn2⟩ := exists_t (57 * n) n (by omega) (by omega) hn
  obtain ⟨t3, ht3, ht3', htn3⟩ := exists_t (2 * n) n (by omega) (by omega) hn
  by_cases h1 : ∀ U ⊆ (univ : Finset α), ∀ U' ⊆ (univ : Finset α), Disjoint U U' →
      1597 * n ≤ U.card → 1597 * n ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', R.Adj u u'
  · exact Or.inl (levelA R (by omega) h1 ht1 ht1' (by omega) (by rw [card_univ]; omega))
  push Not at h1
  obtain ⟨U1, -, U1', -, hd1, hc1, hc1', hno1⟩ := h1
  by_cases h2 : ∀ U ⊆ U1, ∀ U' ⊆ U1, Disjoint U U' →
      57 * n ≤ U.card → 57 * n ≤ U'.card → ∃ u ∈ U, ∃ u' ∈ U', R.Adj u u'
  · exact Or.inl (levelA R (by omega) h2 ht2 ht2' (by omega) (by omega))
  push Not at h2
  obtain ⟨U2, hU2, U2', hU2', hd2, hc2, hc2', hno2⟩ := h2
  right
  have hd21 : Disjoint U2 U1' := disjoint_of_subset_left hU2 hd1
  have hd2'1 : Disjoint U2' U1' := disjoint_of_subset_left hU2' hd1
  have hd3 : Disjoint (U2 ∪ U1') U2' := disjoint_union_left.2 ⟨hd2, hd2'1.symm⟩
  refine levelB (H \ R) (P1 := U2) (P2 := U1') (P3 := U2') (k := n) (t := t3) (by omega) hd21
    hd3 ?_ ?_ ht3 (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro U hU U' hU' h1 h2
    obtain ⟨u, hu, u', hu', hadj⟩ :=
      hJ U U' (disjoint_of_subset_left hU (disjoint_of_subset_right hU' hd21)) h1 h2
    exact ⟨u, hu, u', hu', (sdiff_adj _ _ _ _).2 ⟨hadj, hno1 u (hU2 (hU hu)) u' (hU' hu')⟩⟩
  · intro U hU U' hU' h1 h2
    obtain ⟨u, hu, u', hu', hadj⟩ :=
      hJ U U' (disjoint_of_subset_left hU (disjoint_of_subset_right hU' hd3)) h1 h2
    refine ⟨u, hu, u', hu', (sdiff_adj _ _ _ _).2 ⟨hadj, ?_⟩⟩
    rcases mem_union.1 (hU hu) with h | h
    · exact hno2 u h u' (hU' hu')
    · exact fun hr => hno1 u' (hU2' (hU' hu')) u h hr.symm

/-- A binomial lower bound for `(x + 1) ^ j`. -/
private lemma bernoulli_aux (x : ℕ) : ∀ j : ℕ, x ^ (j + 1) + j * x ^ j ≤ x * (x + 1) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (x + 1) * (x ^ (j + 1) + j * x ^ j) =
        x ^ (j + 1 + 1) + (j + 1) * x ^ (j + 1) + j * x ^ j := by ring
    calc x ^ (j + 1 + 1) + (j + 1) * x ^ (j + 1) ≤ (x + 1) * (x ^ (j + 1) + j * x ^ j) := by
          rw [e]; omega
      _ ≤ (x + 1) * (x * (x + 1) ^ j) := Nat.mul_le_mul_left _ ih
      _ = x * (x + 1) ^ (j + 1) := by ring

/-- For `2 ≤ c`, `2 * (c - 1) ^ c ≤ c ^ c`. -/
private lemma two_mul_pow_le (c : ℕ) (hc : 2 ≤ c) : 2 * (c - 1) ^ c ≤ c ^ c := by
  obtain ⟨x, rfl⟩ : ∃ x, c = x + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := bernoulli_aux x (x + 1)
  have hx : 0 < x := by omega
  apply Nat.le_of_mul_le_mul_left _ hx
  have e : x ^ (x + 1 + 1) = x * x ^ (x + 1) := by ring
  have h2 : x * x ^ (x + 1) ≤ (x + 1) * x ^ (x + 1) := Nat.mul_le_mul_right _ (by omega)
  calc x * (2 * x ^ (x + 1)) = x * x ^ (x + 1) + x * x ^ (x + 1) := by ring
    _ ≤ x ^ (x + 1 + 1) + (x + 1) * x ^ (x + 1) := by rw [e]; omega
    _ ≤ x * (x + 1) ^ (x + 1) := h

/-- The inequality used in the counting argument, with `D = c (2 c + 1)`. -/
private lemma key_ineq (c : ℕ) (hc : 2 ≤ c) :
    4 ^ c * (c - 1) ^ (c * (2 * c + 1)) < c ^ (c * (2 * c + 1)) := by
  have h1 := two_mul_pow_le c hc
  have hpos : 0 < (c - 1) ^ (c * (2 * c + 1)) := pow_pos (by omega) _
  have h4 : 0 < 4 ^ c := by positivity
  calc 4 ^ c * (c - 1) ^ (c * (2 * c + 1)) < 2 ^ (2 * c + 1) * (c - 1) ^ (c * (2 * c + 1)) := by
        apply Nat.mul_lt_mul_of_pos_right _ hpos
        rw [pow_succ, pow_mul]; norm_num
      _ = (2 * (c - 1) ^ c) ^ (2 * c + 1) := by rw [mul_pow, ← pow_mul]
      _ ≤ (c ^ c) ^ (2 * c + 1) := Nat.pow_le_pow_left h1 _
      _ = c ^ (c * (2 * c + 1)) := by rw [← pow_mul]

/-- The union bound of the counting argument. -/
private lemma count_ineq (n c D s : ℕ) (hn : 1 ≤ n) (hc : 2 ≤ c) (hD : 4 ^ c * (c - 1) ^ D < c ^ D)
    (hs : s ≤ 2 ^ (c * n)) :
    s * s * ((c * n - n) ^ (n * D) * (c * n) ^ ((c * n - n) * D)) < (c * n) ^ (c * n * D) := by
  have hS2 : s * s ≤ 4 ^ (c * n) := by
    calc s * s ≤ 2 ^ (c * n) * 2 ^ (c * n) := Nat.mul_le_mul hs hs
      _ = 4 ^ (c * n) := by rw [← mul_pow]; norm_num
  have hNn : c * n - n = (c - 1) * n := by rw [Nat.sub_one_mul]
  have hbase : 4 ^ c * ((c - 1) * n) ^ D < (c * n) ^ D := by
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hD (pow_pos (by omega) _)
  have hmain : 4 ^ (c * n) * (c * n - n) ^ (n * D) < (c * n) ^ (n * D) := by
    have := Nat.pow_lt_pow_left hbase (by omega : n ≠ 0)
    rw [hNn]
    calc 4 ^ (c * n) * ((c - 1) * n) ^ (n * D) = (4 ^ c * ((c - 1) * n) ^ D) ^ n := by ring
      _ < ((c * n) ^ D) ^ n := this
      _ = (c * n) ^ (n * D) := by ring
  have hsplit : c * n * D = n * D + (c * n - n) * D := by
    rw [← add_mul, Nat.add_sub_cancel' (by nlinarith)]
  rw [hsplit, pow_add]
  have hpos : 0 < (c * n) ^ ((c * n - n) * D) := pow_pos (by positivity) _
  calc s * s * ((c * n - n) ^ (n * D) * (c * n) ^ ((c * n - n) * D))
      ≤ 4 ^ (c * n) * ((c * n - n) ^ (n * D) * (c * n) ^ ((c * n - n) * D)) :=
        Nat.mul_le_mul_right _ hS2
    _ = (4 ^ (c * n) * (c * n - n) ^ (n * D)) * (c * n) ^ ((c * n - n) * D) := by ring
    _ < (c * n) ^ (n * D) * (c * n) ^ ((c * n - n) * D) := Nat.mul_lt_mul_of_pos_right hmain hpos

/-- For `1 ≤ n`, `2 ≤ c` and `4 ^ c (c - 1) ^ D < c ^ D`, a graph on `Fin (c n)` with at most
`c n D` edges in which any two disjoint sets of size at least `n` are joined by an edge. Each
vertex chooses `D` neighbours, and the number of choices that leave some pair of `n`-sets
unjoined is smaller than the number of all choices. -/
private theorem exists_joined_graph (n c D : ℕ) (hn : 1 ≤ n) (hc : 2 ≤ c)
    (hD : 4 ^ c * (c - 1) ^ D < c ^ D) :
    ∃ H : SimpleGraph (Fin (c * n)), H.edgeSet.ncard ≤ c * n * D ∧
      ∀ U U' : Finset (Fin (c * n)), Disjoint U U' → n ≤ U.card → n ≤ U'.card →
        ∃ u ∈ U, ∃ u' ∈ U', H.Adj u u' := by
  classical
  let S := (univ : Finset (Fin (c * n))).powersetCard n
  let bad : Finset (Fin (c * n)) × Finset (Fin (c * n)) →
      Finset (Fin (c * n) × Fin D → Fin (c * n)) := fun P =>
    Fintype.piFinset (fun x => if x.1 ∈ P.1 then P.2ᶜ else univ)
  have hbad : ∀ P ∈ S ×ˢ S,
      (bad P).card = (c * n - n) ^ (n * D) * (c * n) ^ ((c * n - n) * D) := by
    intro P hP
    rw [mem_product] at hP
    have h1 : P.1.card = n := (mem_powersetCard.1 hP.1).2
    have h2 : P.2.card = n := (mem_powersetCard.1 hP.2).2
    have e0 : ∀ x : Fin (c * n) × Fin D, (if x.1 ∈ P.1 then P.2ᶜ else univ).card =
        if x.1 ∈ P.1 then c * n - n else c * n := by
      intro x; split_ifs <;> simp [card_compl, h2]
    simp only [bad, Fintype.card_piFinset, e0]
    rw [prod_ite, prod_const, prod_const]
    have e1 : (univ.filter fun x : Fin (c * n) × Fin D => x.1 ∈ P.1) = P.1 ×ˢ univ := by
      ext x; simp
    have e2 : (univ.filter fun x : Fin (c * n) × Fin D => x.1 ∉ P.1) = P.1ᶜ ×ˢ univ := by
      ext x; simp
    rw [e1, e2, card_product, card_product, card_compl, h1]
    simp
  have hlt : ((S ×ˢ S).biUnion bad).card <
      (univ : Finset (Fin (c * n) × Fin D → Fin (c * n))).card := by
    have hSc : S.card ≤ 2 ^ (c * n) := by
      simp only [S, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_le_two_pow _ _
    calc ((S ×ˢ S).biUnion bad).card ≤ ∑ P ∈ S ×ˢ S, (bad P).card := card_biUnion_le
      _ = S.card * S.card * ((c * n - n) ^ (n * D) * (c * n) ^ ((c * n - n) * D)) := by
        rw [sum_congr rfl hbad, sum_const, card_product, smul_eq_mul]
      _ < (c * n) ^ (c * n * D) := count_ineq n c D S.card hn hc hD hSc
      _ = _ := by simp
  obtain ⟨g, -, hg⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨SimpleGraph.fromRel fun u v => ∃ i, g (u, i) = v, ?_, ?_⟩
  · have hsub : (SimpleGraph.fromRel fun u v => ∃ i, g (u, i) = v).edgeSet ⊆
        ((univ : Finset (Fin (c * n) × Fin D)).image fun x => s(x.1, g x) :
          Set (Sym2 (Fin (c * n)))) := by
      intro e he
      induction e using Sym2.ind with
      | mk u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
        obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := he
        · exact mem_coe.2 (mem_image.2 ⟨(u, i), mem_univ _, by simp [hi]⟩)
        · exact mem_coe.2 (mem_image.2 ⟨(v, i), mem_univ _, by simp [hi, Sym2.eq_swap]⟩)
    calc _ ≤ (((univ : Finset (Fin (c * n) × Fin D)).image fun x => s(x.1, g x) :
          Finset (Sym2 (Fin (c * n)))) : Set (Sym2 (Fin (c * n)))).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((univ : Finset (Fin (c * n) × Fin D)).image fun x => s(x.1, g x)).card :=
          Set.ncard_coe_finset _
      _ ≤ (univ : Finset (Fin (c * n) × Fin D)).card := card_image_le
      _ = c * n * D := by simp
  · intro U U' hd hU hU'
    obtain ⟨U0, hU0, hU0c⟩ := exists_subset_card_eq hU
    obtain ⟨U0', hU0', hU0c'⟩ := exists_subset_card_eq hU'
    have hmem : (U0, U0') ∈ S ×ˢ S := by
      simp [S, mem_powersetCard, hU0c, hU0c']
    have hnot : g ∉ bad (U0, U0') := fun h => hg (mem_biUnion.2 ⟨_, hmem, h⟩)
    simp only [bad, Fintype.mem_piFinset, not_forall] at hnot
    obtain ⟨⟨u, i⟩, hx⟩ := hnot
    by_cases hu : u ∈ U0
    · simp only [hu, ite_true, mem_compl, not_not] at hx
      refine ⟨u, hU0 hu, g (u, i), hU0' hx, ?_⟩
      rw [SimpleGraph.fromRel_adj]
      refine ⟨fun h => Finset.disjoint_left.1 hd (hU0 hu) (h ▸ hU0' hx), Or.inl ⟨i, rfl⟩⟩
    · simp [hu] at hx

end Helpers

open Filter

/-- Erdős Problem 720 (c): `R̂(C_n) = o(n²)`, where `C_n` is the cycle with `n` edges. Stated
through host graphs: for every `ε > 0` and all large `n`, some finite graph with at most `ε n²`
edges has a monochromatic `C_n` in every red/blue colouring of its edges. -/
def cycleSizeRamseySubquadratic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
    (H.edgeSet.ncard : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
      ∀ R : SimpleGraph (Fin N), R ≤ H →
        (SimpleGraph.cycleGraph n).IsContained R ∨
          (SimpleGraph.cycleGraph n).IsContained (H \ R)

/--
Resolved true: Beck proved `R̂(C_n) ≪ n`, in particular `R̂(C_n) = o(n²)` (erdosproblems.com/720).
Source: T. F. Bloom, Erdős Problems, Problem #720, https://www.erdosproblems.com/720 (status
PROVED); resolution: J. Beck, On size Ramsey number of paths, trees, and circuits. I, J. Graph
Theory 7 (1983), 115-129, erdosproblems.com/720: 'Answered by Beck, who proved that in fact R̂(P_n)
≪ n and R̂(C_n) ≪ n', https://www.erdosproblems.com/720.
-/
public theorem cycleSizeRamseySubquadratic_holds : cycleSizeRamseySubquadratic
    := by
  intro ε hε
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 ^ 16 := ⟨_, rfl⟩
  have hc1 : 44717 ≤ c := by rw [hc]; norm_num
  rw [Filter.eventually_atTop]
  obtain ⟨n0, hn0⟩ := exists_nat_ge (((c * (c * (2 * c + 1)) : ℕ) : ℝ) / ε)
  refine ⟨max n0 44, fun n hn => ?_⟩
  have hn44 : 44 ≤ n := le_of_max_le_right hn
  have hnn0 : n0 ≤ n := le_of_max_le_left hn
  obtain ⟨H, hE, hJ⟩ := exists_joined_graph n c (c * (2 * c + 1)) (by omega) (by omega)
    (key_ineq c (by omega))
  refine ⟨c * n, H, ?_, fun R _ => ramsey_main H R hn44 hJ (by simp; nlinarith)⟩
  have h1 : (H.edgeSet.ncard : ℝ) ≤ ((c * n * (c * (2 * c + 1)) : ℕ) : ℝ) := by exact_mod_cast hE
  have h2 : ((c * (c * (2 * c + 1)) : ℕ) : ℝ) ≤ ε * n := by
    rw [div_le_iff₀ hε] at hn0
    have : (n0 : ℝ) ≤ n := by exact_mod_cast hnn0
    nlinarith
  have h3 : ((c * n * (c * (2 * c + 1)) : ℕ) : ℝ) = ((c * (c * (2 * c + 1)) : ℕ) : ℝ) * n := by
    push_cast; ring
  have hn' : (0 : ℝ) ≤ n := by positivity
  rw [h3] at h1
  nlinarith

end MathlibExt.GraphTheory.SizeRamseyPathsCyclesErdosProblem720Wanted
