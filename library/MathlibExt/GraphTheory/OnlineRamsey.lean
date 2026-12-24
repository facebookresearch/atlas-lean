/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An exponential lower bound for diagonal online Ramsey numbers

Builder draws a fresh edge between distinct natural numbers at each turn. Painter colours
it red or blue. If Builder can force a monochromatic clique of order `n` starting with no
edges, then for all sufficiently large `n` the number of turns needed is at least
`(√2 + ε) ^ n` for a fixed real `ε > 0`.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`UM-20000929`, `AIM-COMBINATORICS-0054`), CC BY 4.0.

## References

* [AIM workshop, *Graph Ramsey theory* (problem list, Problem 7)
  (not read; unverified)][aimGraphRamsey].
* [D. Conlon, J. Fox, A. Grinshpun and X. He, *Online Ramsey numbers and the subgraph query
  problem* (Corollary 2 and Theorem 1) (not read; unverified)][conlon2019online].
-/

public section

namespace MathlibExt.GraphTheory.OnlineRamseyExponentialLowerBoundAIMCombinatoricsProblem54Wanted

/-- A position of the online Ramsey game on the vertex set `ℕ`: the edges Builder has drawn so
far, each with the colour Painter gave it (`true` red, `false` blue). -/
abbrev OnlineRamseyPosition : Type := List (Sym2 ℕ × Bool)

/-- Some colour class of the position contains a complete graph on `n` vertices. -/
@[expose] def HasMonochromaticClique (n : ℕ) (P : OnlineRamseyPosition) : Prop :=
  ∃ b : Bool, ∃ S : Finset ℕ, S.card = n ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (s(x, y), b) ∈ P

/-- From position `P`, Builder can force a monochromatic `K_n` within `k` more moves: each move
draws a new edge `xy` and Painter colours it either way. -/
@[expose] def BuilderForcesWithin (n : ℕ) : ℕ → OnlineRamseyPosition → Prop
  | 0, P => HasMonochromaticClique n P
  | k + 1, P => HasMonochromaticClique n P ∨
      ∃ x y : ℕ, x ≠ y ∧ (∀ b : Bool, (s(x, y), b) ∉ P) ∧
        ∀ b : Bool, BuilderForcesWithin n k ((s(x, y), b) :: P)

/-- The assertion that for some real `ε > 0` and all sufficiently large `n`, Builder cannot
force a monochromatic `K_n` from the empty position in fewer than `(√2 + ε)ⁿ` moves. In each
move Builder draws a fresh edge between distinct natural numbers and Painter assigns it either
of two colours.

Source: [AIM workshop, *Graph Ramsey theory* (problem list, Problem 7)
(not read; unverified)][aimGraphRamsey]. -/
@[expose] def onlineRamseyExceedsSqrtTwoPower : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
    BuilderForcesWithin n k [] → (Real.sqrt 2 + ε) ^ n ≤ k

open Finset

private abbrev Edges := Finset (Sym2 ℕ)

private def edges (P : OnlineRamseyPosition) (b : Bool) : Edges :=
  ((P.filter fun p => p.2 == b).map Prod.fst).toFinset

private lemma mem_edges {P : OnlineRamseyPosition} {b : Bool} {e : Sym2 ℕ} :
    e ∈ edges P b ↔ (e, b) ∈ P := by
  simp [edges]

-- Fix n = d + 2*m with d ≥ 2. At level i ≤ m we count sets of size d + 2*i only if
-- every vertex cover of the drawn edges on the set has size at least 2*i. In a given
-- colour the score is zero if the other colour occurs, and 2^(number of edges) otherwise.
private def high (i : ℕ) (E : Edges) : Prop :=
  ∀ C : Finset ℕ, (∀ u v, s(u, v) ∈ E → u ∈ C ∨ v ∈ C) → 2 * i ≤ C.card

noncomputable section

open Classical in
private def score (i : ℕ) (E F : Edges) : ℕ :=
  if F = ∅ ∧ high i E then 2 ^ E.card else 0

private def weight (i : ℕ) (E F : Edges) (S : Finset ℕ) : ℕ :=
  score i (E ∩ S.sym2) (F ∩ S.sym2)

variable {E F : Finset (Sym2 ℕ)} {x y i m d : ℕ} {S V : Finset ℕ}

-- If the new edge raises the threshold, an old small cover misses both endpoints.
-- Every old edge lost on deleting them therefore joins one of them to the cover.
private lemma crossing (h : high (i + 1) (insert s(x, y) (E ∩ S.sym2)))
    (hold : ¬ high (i + 1) (E ∩ S.sym2)) :
    high i (E ∩ (S \ {x, y}).sym2) ∧
      (E ∩ S.sym2).card ≤ (E ∩ (S \ {x, y}).sym2).card + 4 * (i + 1) := by
  unfold high at hold
  push Not at hold
  obtain ⟨C, hc, hsmall⟩ := hold
  have hmiss : ¬(x ∈ C ∨ y ∈ C) := by
    intro hhit
    refine hsmall.not_ge (h C ?_)
    intro u v huv
    rcases mem_insert.mp huv with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exact hc u v he
  constructor
  · intro D hd
    have hcard := h (D ∪ {x, y}) (by
      intro u v huv
      rcases mem_insert.mp huv with he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      obtain ⟨he, hs⟩ := mem_inter.mp he
      obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp hs
      by_cases hu' : u ∈ ({x, y} : Finset ℕ)
      · exact .inl (mem_union_right _ hu')
      by_cases hv' : v ∈ ({x, y} : Finset ℕ)
      · exact .inr (mem_union_right _ hv')
      have hcov := hd u v (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr
        ⟨mem_sdiff.mpr ⟨hu, hu'⟩, mem_sdiff.mpr ⟨hv, hv'⟩⟩⟩)
      exact hcov.imp (mem_union_left _) (mem_union_left _))
    have := card_union_le D ({x, y} : Finset ℕ)
    have hp := card_insert_le x ({y} : Finset ℕ)
    rw [card_singleton] at hp
    omega
  · let star (a : ℕ) := C.image fun b => s(a, b)
    have hstar (a b : ℕ) (ha : a ∈ ({x, y} : Finset ℕ)) (he : s(a, b) ∈ E ∩ S.sym2) :
        s(a, b) ∈ star x ∪ star y := by
      have hb := (hc a b he).resolve_left (by simp at ha; grind)
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_union_left _ (mem_image_of_mem _ hb)
      obtain rfl := mem_singleton.mp ha
      exact mem_union_right _ (mem_image_of_mem _ hb)
    have sub : E ∩ S.sym2 ⊆ (E ∩ (S \ {x, y}).sym2) ∪ (star x ∪ star y) := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        intro he
        by_cases hu : u ∈ ({x, y} : Finset ℕ)
        · exact mem_union_right _ (hstar u v hu he)
        by_cases hv : v ∈ ({x, y} : Finset ℕ)
        · rw [Sym2.eq_swap] at he ⊢
          exact mem_union_right _ (hstar v u hv he)
        obtain ⟨he, hs⟩ := mem_inter.mp he
        obtain ⟨hu', hv'⟩ := mk_mem_sym2_iff.mp hs
        exact mem_union_left _ (mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr
          ⟨mem_sdiff.mpr ⟨hu', hu⟩, mem_sdiff.mpr ⟨hv', hv⟩⟩⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    have hx : (star x).card ≤ C.card := card_image_le
    have hy : (star y).card ≤ C.card := card_image_le
    have := card_union_le (star x) (star y)
    omega

-- Inside a set, one reply kills its score; the other can at most double it,
-- apart from sets which cross the cover threshold for the first time.
private lemma weight_step (hi : i ≤ m) (E F : Edges) (S : Finset ℕ) (x y : ℕ) :
    weight i (insert s(x, y) E) F S + weight i E (insert s(x, y) F) S ≤
      2 * (weight i E F S + if 0 < i ∧ ({x, y} : Finset ℕ) ⊆ S then
        2 ^ (4 * m) * weight (i - 1) E F (S \ {x, y}) else 0) := by
  by_cases hs : s(x, y) ∈ S.sym2
  · have hsub : ({x, y} : Finset ℕ) ⊆ S := by
      simpa [insert_subset_iff] using mk_mem_sym2_iff.mp hs
    unfold weight
    rw [insert_inter_of_mem hs, insert_inter_of_mem hs]
    have hz : score i (E ∩ S.sym2) (insert s(x, y) (F ∩ S.sym2)) = 0 := by simp [score]
    rw [hz, add_zero]
    unfold score
    by_cases hnew : F ∩ S.sym2 = ∅ ∧ high i (insert s(x, y) (E ∩ S.sym2))
    · rw [ite_eq_left hnew]
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) (card_insert_le _ _)).trans ?_
      rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
      by_cases hold : high i (E ∩ S.sym2)
      · rw [ite_eq_left ⟨hnew.1, hold⟩]
        exact Nat.le_add_right _ _
      cases i with
      | zero => exact (hold (by intro C _; simp)).elim
      | succ j =>
        obtain ⟨hlower, hcard⟩ := crossing hnew.2 hold
        have hclear : F ∩ (S \ {x, y}).sym2 = ∅ := by
          refine Subset.antisymm ?_ (empty_subset _)
          exact (inter_subset_inter (Subset.refl F) (sym2_mono sdiff_subset)).trans hnew.1.le
        rw [ite_eq_right (fun h => hold h.2), zero_add, ite_eq_left ⟨Nat.succ_pos _, hsub⟩,
          Nat.add_sub_cancel, ite_eq_left ⟨hclear, hlower⟩, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [ite_eq_right hnew]
      exact Nat.zero_le _
  · simp only [weight, insert_inter_of_notMem hs]
    omega

private def layer (V : Finset ℕ) (d i : ℕ) (E F : Edges) : ℕ :=
  ∑ S ∈ V.powersetCard (d + 2 * i), weight i E F S

-- Deleting both endpoints of this query is injective on sets containing the edge.
-- At a threshold crossing the deletion loses at most 4*m old edges and leaves a set
-- counted at the previous level, so we charge at most 2^(4*m) times its weight.
private lemma charges_le (hxy : x ≠ y) (E F : Edges) (V : Finset ℕ) (d i m : ℕ) :
    (∑ S ∈ V.powersetCard (d + 2 * i), if 0 < i ∧ ({x, y} : Finset ℕ) ⊆ S then
        2 ^ (4 * m) * weight (i - 1) E F (S \ {x, y}) else 0) ≤
      if 0 < i then 2 ^ (4 * m) * layer V d (i - 1) E F else 0 := by
  by_cases hi : 0 < i
  · rw [ite_eq_left hi, ← sum_filter, layer, mul_sum]
    refine sum_le_sum_of_injOn (fun S => S \ {x, y}) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => Nat.zero_le _)
    · intro S hS T hT he
      dsimp only at he
      rw [← sdiff_union_of_subset (mem_filter.mp hS).2.2, he,
        sdiff_union_of_subset (mem_filter.mp hT).2.2]
    · intro T hT
      obtain ⟨S, hs, rfl⟩ := mem_image.mp hT
      obtain ⟨hs, -, hsub⟩ := mem_filter.mp hs
      obtain ⟨hsv, hcard⟩ := mem_powersetCard.mp hs
      refine mem_powersetCard.mpr ⟨sdiff_subset.trans hsv, ?_⟩
      have := card_sdiff_add_card_eq_card hsub
      rw [card_pair hxy] at this
      omega
  · simp [hi]

private lemma layer_step (hi : i ≤ m) (hxy : x ≠ y) (V : Finset ℕ) (d : ℕ) (E F : Edges) :
    layer V d i (insert s(x, y) E) F + layer V d i E (insert s(x, y) F) ≤
      2 * (layer V d i E F + if 0 < i then 2 ^ (4 * m) * layer V d (i - 1) E F else 0) := by
  unfold layer
  rw [← sum_add_distrib]
  refine (sum_le_sum fun S _ => weight_step hi E F S x y).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (charges_le hxy E F V d i m) _)

-- The level-i potential includes lower levels with a factor t * 2^(4*m) for
-- each step down. Decreasing t by one pays for the new charges at every level.
private def budget (V : Finset ℕ) (d m t : ℕ) (E F : Edges) : ℕ → ℕ
  | 0 => layer V d 0 E F
  | i + 1 => layer V d (i + 1) E F + t * 2 ^ (4 * m) * budget V d m t E F i

private lemma layer_le_budget (V : Finset ℕ) (d m t : ℕ) (E F : Edges) (i : ℕ) :
    layer V d i E F ≤ budget V d m t E F i := by
  cases i <;> simp [budget]

private lemma budget_step (hi : i ≤ m) (hxy : x ≠ y) (V : Finset ℕ) (d t : ℕ) (E F : Edges) :
    budget V d m t (insert s(x, y) E) F i + budget V d m t E (insert s(x, y) F) i ≤
      2 * budget V d m (t + 1) E F i := by
  induction i with
  | zero => simpa [budget] using layer_step hi hxy V d E F
  | succ j ih =>
    have h := layer_step hi hxy V d E F
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at h
    have h₁ := Nat.mul_le_mul_left (t * 2 ^ (4 * m)) (ih (by omega))
    have h₂ := Nat.mul_le_mul_left (2 * 2 ^ (4 * m)) (layer_le_budget V d m (t + 1) E F j)
    rw [budget, budget, budget]
    linarith only [h, h₁, h₂]

private def potential (V : Finset ℕ) (d m t : ℕ) (P : OnlineRamseyPosition) : ℕ :=
  budget V d m t (edges P true) (edges P false) m +
    budget V d m t (edges P false) (edges P true) m

private lemma potential_step (hxy : x ≠ y) (V : Finset ℕ) (d m t : ℕ) (P : OnlineRamseyPosition) :
    potential V d m t ((s(x, y), true) :: P) + potential V d m t ((s(x, y), false) :: P) ≤
      2 * potential V d m (t + 1) P := by
  have hr := budget_step (le_refl m) hxy V d t (edges P true) (edges P false)
  have hb := budget_step (le_refl m) hxy V d t (edges P false) (edges P true)
  simp [potential, edges] at hr hb ⊢
  omega

private lemma budget_empty (V : Finset ℕ) (d m t i : ℕ) :
    budget V d m t ∅ ∅ i = (t * 2 ^ (4 * m)) ^ i * V.card.choose d := by
  induction i with
  | zero => simp [budget, layer, weight, score, high]
  | succ j ih =>
    have low : ¬ high (j + 1) ∅ := fun h => by simpa using h ∅ (by simp)
    rw [budget, ih, pow_succ']
    simp [layer, weight, score, low, mul_assoc]

-- The board V is finite, but Builder can name arbitrary natural numbers. A lists the
-- vertices used so far. An unused slot can always stand for a new vertex.
private def supported (P : OnlineRamseyPosition) (A : Finset ℕ) : Prop :=
  ∀ u v b, (s(u, v), b) ∈ P → u ∈ A ∧ v ∈ A

variable {P : OnlineRamseyPosition} {A : Finset ℕ}

private lemma budget_map (hP : supported P A) (f : ℕ ≃ ℕ) (hf : ∀ a ∈ A, f.symm a = a)
    (V : Finset ℕ) (d m t i : ℕ) (b c : Bool) :
    budget (V.map f.toEmbedding) d m t (edges P b) (edges P c) i =
      budget V d m t (edges P b) (edges P c) i := by
  have hin (S : Finset ℕ) (a : Bool) :
      edges P a ∩ (S.map f.toEmbedding).sym2 = edges P a ∩ S.sym2 := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_inter, mem_edges, mk_mem_sym2_iff, mem_map_equiv]
      by_cases he : (s(u, v), a) ∈ P
      · obtain ⟨hu, hv⟩ := hP u v a he
        rw [hf u hu, hf v hv]
      · simp [he]
  have heq (j : ℕ) : layer (V.map f.toEmbedding) d j (edges P b) (edges P c) =
      layer V d j (edges P b) (edges P c) := by
    rw [layer, layer, powersetCard_map, sum_map]
    apply sum_congr rfl
    intro S _
    change weight j _ _ (S.map f.toEmbedding) = _
    rw [weight, weight, hin, hin]
  induction i with
  | zero => exact heq 0
  | succ j ih => rw [budget, budget, ih, heq]

private lemma make_room (hP : supported P A) (hV : A ⊆ V) (hfree : A.card < V.card)
    (x d m t : ℕ) : ∃ W : Finset ℕ, insert x A ⊆ W ∧ W.card = V.card ∧
      potential W d m t P = potential V d m t P := by
  by_cases hx : x ∈ V
  · exact ⟨V, insert_subset hx hV, rfl, rfl⟩
  obtain ⟨z, hz, hza⟩ := exists_mem_notMem_of_card_lt_card hfree
  let f := Equiv.swap x z
  have hf (a : ℕ) (ha : a ∈ A) : f.symm a = a := by
    exact Equiv.swap_apply_of_ne_of_ne (fun he => hx (he ▸ hV ha)) (fun he => hza (he ▸ ha))
  refine ⟨V.map f.toEmbedding, insert_subset ?_ ?_, card_map _, ?_⟩
  · rw [mem_map_equiv]
    simpa [f] using hz
  · intro a ha
    rw [mem_map_equiv, hf a ha]
    exact hV ha
  · rw [potential, potential, budget_map hP f hf, budget_map hP f hf]

private def legal (P : OnlineRamseyPosition) : Prop :=
  ∀ u v b, (s(u, v), b) ∈ P → u ≠ v ∧ (s(u, v), !b) ∉ P

private lemma legal_cons (hp : legal P) (hxy : x ≠ y) (hf : ∀ b : Bool, (s(x, y), b) ∉ P)
    (c : Bool) : legal ((s(x, y), c) :: P) := by
  intro u v b hb
  simp only [List.mem_cons, Prod.mk.injEq] at hb ⊢
  rcases hb with ⟨he, rfl⟩ | he
  · rw [he]
    refine ⟨?_, by simp [hf]⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hxy | exact hxy.symm
  · refine ⟨(hp u v b he).1, ?_⟩
    rintro (⟨h, -⟩ | h)
    · rw [h] at he
      exact hf b he
    · exact (hp u v b he).2 h

private lemma clique_budget (hd : 0 < d) (hs : S.card = d + 2 * m) (hsv : S ⊆ V)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ E) (hF : F ∩ S.sym2 = ∅) (t : ℕ) :
    2 ^ (d + 2 * m).choose 2 ≤ budget V d m t E F m := by
  have hh : high m (E ∩ S.sym2) := by
    intro C hc
    have hsmall : (S \ C).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro u hu v hv
      obtain ⟨hu, huc⟩ := mem_sdiff.mp hu
      obtain ⟨hv, hvc⟩ := mem_sdiff.mp hv
      by_contra hne
      exact (hc u v (mem_inter.mpr ⟨hcl u hu v hv hne, mk_mem_sym2_iff.mpr ⟨hu, hv⟩⟩)).elim
        huc hvc
    have := card_sdiff_add_card_inter S C
    have := card_le_card (inter_subset_right (s₁ := S) (s₂ := C))
    omega
  have hsize : (d + 2 * m).choose 2 ≤ (E ∩ S.sym2).card := by
    rw [← hs, ← Sym2.card_image_offDiag]
    apply card_le_card
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp he
    obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp huv
    exact mem_inter.mpr ⟨hcl u hu v hv hne, mk_mem_sym2_iff.mpr ⟨hu, hv⟩⟩
  refine le_trans ?_ (layer_le_budget V d m t E F m)
  refine le_trans ?_ (single_le_sum (f := weight m E F) (fun _ _ => Nat.zero_le _)
    (mem_powersetCard.mpr ⟨hsv, hs⟩))
  rw [weight, score, ite_eq_left ⟨hF, hh⟩]
  exact Nat.pow_le_pow_right (by decide) hsize

private lemma clique_potential (hd : 2 ≤ d) (hp : legal P) (hsupp : supported P A)
    (hV : A ⊆ V) (hcl : HasMonochromaticClique (d + 2 * m) P) (t : ℕ) :
    2 ^ (d + 2 * m).choose 2 ≤ potential V d m t P := by
  obtain ⟨b, S, hs, hall⟩ := hcl
  have hsv : S ⊆ V := by
    intro u hu
    obtain ⟨v, hv, hvu⟩ := exists_mem_ne (show 1 < S.card by omega) u
    exact hV (hsupp u v b (hall u hu v hv hvu.symm)).1
  have he : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ edges P b :=
    fun u hu v hv hne => mem_edges.mpr (hall u hu v hv hne)
  have hf : edges P (!b) ∩ S.sym2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he'
      obtain ⟨hb, hs'⟩ := mem_inter.mp he'
      obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp hs'
      have hb' := mem_edges.mp hb
      exact (hp u v b (hall u hu v hv (hp u v (!b) hb').1)).2 hb'
  have h := clique_budget (by omega : 0 < d) hs hsv he hf t
  unfold potential
  cases b
  · exact h.trans (Nat.le_add_left _ _)
  · exact h.trans (Nat.le_add_right _ _)

-- Average over the two possible replies to each query, not over a fixed graph. If
-- both replies let Builder force a clique, the top level's clique weight is a lower
-- bound on the average and hence on the current potential.
private lemma forced_potential (hd : 2 ≤ d) (hp : legal P) (hsupp : supported P A)
    (hV : A ⊆ V) {t : ℕ} (hroom : A.card + 2 * t ≤ V.card)
    (hforce : BuilderForcesWithin (d + 2 * m) t P) :
    2 ^ (d + 2 * m).choose 2 ≤ potential V d m t P := by
  induction t generalizing P A V with
  | zero => exact clique_potential hd hp hsupp hV (by simpa [BuilderForcesWithin] using hforce) 0
  | succ t ih =>
    rw [BuilderForcesWithin] at hforce
    rcases hforce with hc | ⟨x, y, hxy, hf, hnext⟩
    · exact clique_potential hd hp hsupp hV hc _
    obtain ⟨U, hu, huc, hpu⟩ := make_room hsupp hV (by omega) x d m (t + 1)
    have hx : supported P (insert x A) := by
      intro u v b he
      exact (hsupp u v b he).imp (mem_insert_of_mem) (mem_insert_of_mem)
    have hxcard := card_insert_le x A
    obtain ⟨W, hw, hwc, hpw⟩ := make_room hx hu (by omega) y d m (t + 1)
    have hchild (c : Bool) :
        2 ^ (d + 2 * m).choose 2 ≤ potential W d m t ((s(x, y), c) :: P) := by
      refine ih (legal_cons hp hxy hf c) ?_ hw ?_ (hnext c)
      · intro u v b he
        rcases List.mem_cons.mp he with he | he
        · rcases Sym2.eq_iff.mp (Prod.mk.inj he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · exact (hx u v b he).imp (mem_insert_of_mem) (mem_insert_of_mem)
      · have := card_insert_le y (insert x A)
        omega
    have havg := potential_step hxy W d m t P
    rw [hpw, hpu] at havg
    have := hchild true
    have := hchild false
    omega

-- Only the bottom level contributes initially, with at most (2*k)^d sets per colour.
-- Each step down costs a factor k * 2^(4*m), saving m powers of k overall compared
-- with counting all n-sets on the board at once.
private lemma query_bound (hd : 2 ≤ d) {k : ℕ} (hf : BuilderForcesWithin (d + 2 * m) k []) :
    2 ^ (d + 2 * m).choose 2 ≤ 2 ^ (1 + 4 * m * m + d) * k ^ (m + d) := by
  have h := forced_potential (A := ∅) (V := range (2 * k)) hd (by simp [legal])
    (by simp [supported]) (empty_subset _) (by simp) hf
  simp only [potential, show ∀ b, edges [] b = ∅ from by simp [edges], budget_empty,
    card_range, ← two_mul] at h
  refine h.trans ?_
  calc
    _ ≤ 2 * ((k * 2 ^ (4 * m)) ^ m * (2 * k) ^ d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
    _ = _ := by
      rw [mul_pow, mul_pow, pow_add, pow_add, pow_one, pow_mul 2 (4 * m) m, pow_add]
      ring

-- Choose m close to n / 16. Raising the bound to the 128th power avoids
-- fractional exponents: (17 / 12)^128 < 2^65, but 65/128 is bigger than 1/2.
private lemma exponent_gap {n : ℕ} (hn : 256 ≤ n) (hm : m = n / 16) (hd : d + 2 * m = n) :
    (1 + 4 * m * m + d) * 128 + 65 * n * (m + d) < n.choose 2 * 128 := by
  have h₁ := Nat.mul_le_mul_left n (show 16 ≤ m by omega)
  have h₂ := Nat.mul_le_mul_left m (show 16 * m ≤ n by omega)
  have h₃ := Nat.mul_le_mul_left n (show n ≤ 17 * m by omega)
  have h₄ := congrArg (n * ·) hd
  have h₅ : n * n ≤ 2 * n.choose 2 + n + 1 := by
    have hpred : n * n = n * (n - 1) + n := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [Nat.choose_two_right]
    omega
  linarith only [hn, h₁, h₂, h₃, h₄, h₅, show d ≤ n by omega]

private lemma exponential_bound {n k : ℕ} (hn : 256 ≤ n) (hf : BuilderForcesWithin n k []) :
    (17 / 12 : ℝ) ^ n ≤ k := by
  let m := n / 16
  let d := n - 2 * m
  have hd : d + 2 * m = n := by unfold d m; omega
  have h := query_bound (m := m) (d := d) (by unfold d m; omega) (k := k) (by rwa [hd])
  rw [hd] at h
  by_contra! hk
  have hpow : k ^ 128 ≤ 2 ^ (65 * n) := by
    have hreal : (k : ℝ) ^ 128 ≤ 2 ^ (65 * n) := by
      refine (pow_le_pow_left₀ (by positivity) hk.le 128).trans ?_
      rw [pow_right_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) n
    exact_mod_cast hreal
  have hu : 2 ^ (n.choose 2 * 128) ≤ 2 ^ ((1 + 4 * m * m + d) * 128 + 65 * n * (m + d)) := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left h 128).trans ?_
    rw [mul_pow, pow_right_comm k, pow_add 2 (_ * 128) (65 * n * (m + d)),
      pow_mul 2 _ 128, pow_mul 2 (65 * n)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow _)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (exponent_gap hn rfl hd)).not_ge hu

end

/--
Resolved true: Conlon, Fox, Grinshpun and He proved `r̃(n, n) ≥ 2^{(2 - √2) n - O(1)}` (Corollary
2), an exponential improvement on the classical `2^{n/2 - 1}`; since `2^{2 - √2} ≈ 1.5009 > √2`,
this gives the bound with any `ε < 2^{2 - √2} - √2` for large `n`. Source: AIM workshop Graph Ramsey
theory, problem list, https://www.overleaf.com/read/mnvcscjjysvg, Problem 7 (online Ramsey numbers);
resolution: D. Conlon, J. Fox, A. Grinshpun and X. He, Online Ramsey numbers and the subgraph query
problem, in Building Bridges II, Bolyai Soc. Math. Stud., Springer (2019), 159-194,
arXiv:1806.09726, Corollary 2: r̃(n) ≥ 2^{(2 - √2) n - O(1)} for the diagonal online Ramsey numbers
(from Theorem 1 with Painter playing randomly); 2^{2 - √2} ≈ 1.5009 > √2,
https://doi.org/10.1007/978-3-662-59204-5_4.
-/
theorem onlineRamseyExceedsSqrtTwoPower_holds : onlineRamseyExceedsSqrtTwoPower := by
  refine ⟨17 / 12 - Real.sqrt 2, sub_pos.mpr ?_, 256, ?_⟩
  · exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 17 / 12)).mpr (by norm_num)
  · intro n hn k hf
    rw [add_sub_cancel]
    exact exponential_bound hn hf

end MathlibExt.GraphTheory.OnlineRamseyExponentialLowerBoundAIMCombinatoricsProblem54Wanted
