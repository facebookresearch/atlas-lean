/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Coins meeting part of an edge

For an edge `e` and a set `s ⊆ e` of its vertices, `meetCoins H e s` is the set of coins of a
nibble round (see `PseudorandomMatching.RoundLaw`) that hit `s` other than the coin of `e`
itself: the coins of the edges `f ≠ e` meeting `s` and the equalising coins of the vertices of
`s`. For `s = e` these are the coins `otherCoins H e`; for `s = e \ {v}` they are the coins that
can destroy `e` without hitting `v`, which control the degree of `v` after the round.

In a linear hypergraph with all degrees at most `D`, the total probability of these coins is at
most $|s| \varepsilon$ for $p = \varepsilon / D$, and the probability that none of them fires
is $(1 - p)^{|s| (D - 1)}$. This file also collects the elementary inequalities used to compare
these quantities, for the nibble behind Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

/-! ### Elementary inequalities -/

/-- **Weierstrass product inequality.** For a finite index set $A$ and real numbers $q_c \in [0, 1]$
($c \in A$),
$$1 - \sum_{c \in A} q_c \le \prod_{c \in A} (1 - q_c).$$

This classical inequality is derived here, by induction on $A$. -/
theorem one_sub_sum_le_prod {ι : Type*} (A : Finset ι) (q : ι → ℝ)
    (hq : ∀ c ∈ A, 0 ≤ q c ∧ q c ≤ 1) : 1 - ∑ c ∈ A, q c ≤ ∏ c ∈ A, (1 - q c) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hA := ih fun c hc => hq c (mem_insert_of_mem hc)
    have hqa := hq a (mem_insert_self a A)
    have hs : 0 ≤ ∑ c ∈ A, q c := sum_nonneg fun c hc => (hq c (mem_insert_of_mem hc)).1
    nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 - q a)]

-- **Sum over ordered pairs of distinct elements.** For $q \ge 0$, $\sum_{(c, c') \in A^2,\, c \ne
-- c'} q_c q_{c'} \le \bigl(\sum_{c \in A} q_c\bigr)^2$.
theorem sum_offDiag_le_sq {ι : Type*} (A : Finset ι) (q : ι → ℝ)
    (hq : ∀ c ∈ A, 0 ≤ q c) : ∑ x ∈ A.offDiag, q x.1 * q x.2 ≤ (∑ c ∈ A, q c) ^ 2 := by
  calc ∑ x ∈ A.offDiag, q x.1 * q x.2 ≤ ∑ x ∈ A ×ˢ A, q x.1 * q x.2 :=
        sum_le_sum_of_subset_of_nonneg
          (fun x hx => mem_product.2 ⟨(mem_offDiag.1 hx).1, (mem_offDiag.1 hx).2.1⟩)
          fun x hx _ => mul_nonneg (hq _ (mem_product.1 hx).1) (hq _ (mem_product.1 hx).2)
    _ = (∑ c ∈ A, q c) ^ 2 := by rw [sum_product, sq, sum_mul_sum]

/-- **Equalising-coin probability, upper bound.** For $0 \le p < 1$ and $x \ge 0$,
$1 - (1 - p)^x \le p (x + 1)$. -/
private theorem eqProb_le {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hx : 0 ≤ x) :
    eqProb p x ≤ p * (x + 1) := by
  unfold eqProb
  rcases le_total x 1 with hx1 | hx1
  · have h := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - p) (by linarith) hx1
    rw [Real.rpow_one] at h
    nlinarith
  · have h := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ -p) hx1
    rw [← sub_eq_add_neg] at h
    nlinarith

/-! ### Counting in linear hypergraphs -/

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

-- In a linear hypergraph, at most one edge contains two given distinct vertices.
theorem card_filter_mem_mem_le_one (hH : IsLinear H) {u v : V} (huv : u ≠ v) :
    (H.filter fun e => v ∈ e ∧ u ∈ e).card ≤ 1 := by
  refine card_le_one.2 fun e he e' he' => ?_
  by_contra hne
  rw [mem_filter] at he he'
  have hsub : ({u, v} : Finset V) ⊆ e ∩ e' := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.2 ⟨he.2.2, he'.2.2⟩
    · exact mem_inter.2 ⟨he.2.1, he'.2.1⟩
  have h1 := card_le_card hsub
  rw [card_pair huv] at h1
  have := hH e he.1 e' he'.1 hne
  omega

/-- **Edges meeting part of an edge of a linear hypergraph.** For an edge `e` of a linear
hypergraph `H` and `s ⊆ e`, the number of edges $f \ne e$ of `H` meeting `s` is
$\sum_{u \in s} (d_H(u) - 1)$. -/
private theorem card_filter_ne_inter_nonempty_of_subset (hH : IsLinear H) {e s : Finset V}
    (he : e ∈ H) (hs : s ⊆ e) :
    (H.filter fun f => f ≠ e ∧ (f ∩ s).Nonempty).card = ∑ u ∈ s, (degree H u - 1) := by
  have hdisj : (s : Set V).PairwiseDisjoint fun u => (H.filter fun f => u ∈ f).erase e := by
    intro v hv w hw hvw
    rw [Function.onFun, disjoint_left]
    intro f hfv hfw
    rw [mem_erase, mem_filter] at hfv hfw
    have hsub : ({v, w} : Finset V) ⊆ f ∩ e := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨hfv.2.2, hs hv⟩
      · exact mem_inter.2 ⟨hfw.2.2, hs hw⟩
    have h1 := card_le_card hsub
    rw [card_pair hvw] at h1
    have h2 := hH f hfv.2.1 e he hfv.1
    omega
  have hset : H.filter (fun f => f ≠ e ∧ (f ∩ s).Nonempty) =
      s.biUnion fun u => (H.filter fun f => u ∈ f).erase e := by
    ext f
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hfH, hne, w, hw⟩
      rw [mem_inter] at hw
      exact ⟨w, hw.2, mem_erase.2 ⟨hne, mem_filter.2 ⟨hfH, hw.1⟩⟩⟩
    · rintro ⟨w, hws, hf⟩
      rw [mem_erase, mem_filter] at hf
      exact ⟨hf.2.1, hf.1, w, mem_inter.2 ⟨hf.2.2, hws⟩⟩
  rw [hset, card_biUnion hdisj]
  exact sum_congr rfl fun u hu => by
    rw [card_erase_of_mem (mem_filter.2 ⟨he, hs hu⟩), degree]

-- **Edges through a vertex meeting another edge.** In a linear hypergraph, the edges `e ∋ v` with
-- `e ≠ f` and $f \cap (e \setminus \{v\}) \ne \emptyset$ number at most `|f|`.
theorem card_filter_meet_erase_le (hH : IsLinear H) (f : Finset V) (v : V) :
    (H.filter fun e => v ∈ e ∧ f ≠ e ∧ (f ∩ e.erase v).Nonempty).card ≤ f.card := by
  calc (H.filter fun e => v ∈ e ∧ f ≠ e ∧ (f ∩ e.erase v).Nonempty).card
      ≤ (f.biUnion fun u => (H.filter fun e => v ∈ e ∧ u ∈ e).filter fun _ => u ≠ v).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨heH, hv, -, u, hu⟩ := mem_filter.1 he
        rw [mem_inter, mem_erase] at hu
        exact mem_biUnion.2 ⟨u, hu.1, mem_filter.2 ⟨mem_filter.2 ⟨heH, hv, hu.2.2⟩, hu.2.1⟩⟩
    _ ≤ ∑ u ∈ f, ((H.filter fun e => v ∈ e ∧ u ∈ e).filter fun _ => u ≠ v).card :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ f, 1 := by
        refine sum_le_sum fun u _ => ?_
        by_cases huv : u = v
        · simp [huv]
        · exact (card_le_card (filter_subset _ _)).trans (card_filter_mem_mem_le_one hH huv)
    _ = f.card := by simp

/-! ### Coins meeting part of an edge -/

-- **Coins meeting part of an edge.** For an edge `e` and a vertex set `s`, the coins of the edges
-- `f ≠ e` of `H` that meet `s`, and the equalising coins of the vertices of `s`.
def meetCoins (H : Finset (Finset V)) (e s : Finset V) : Finset (Coin H) :=
  ((H.attach.filter fun f => f.1 ≠ e ∧ (f.1 ∩ s).Nonempty).map Function.Embedding.inl) ∪
    s.map Function.Embedding.inr

-- **Coins hitting a vertex set.** The coins of the edges of `H` that meet `e`, and the equalising
-- coins of the vertices of `e`; for an edge `e ∈ H` this includes the coin of `e`.
def hitCoinsOf (H : Finset (Finset V)) (e : Finset V) : Finset (Coin H) :=
  ((H.attach.filter fun f => (f.1 ∩ e).Nonempty).map Function.Embedding.inl) ∪
    e.map Function.Embedding.inr

theorem otherCoins_eq_meetCoins (e : Finset V) : otherCoins H e = meetCoins H e e := rfl

theorem mem_meetCoins_inl {e s : Finset V} {f : {e // e ∈ H}} :
    (Sum.inl f : Coin H) ∈ meetCoins H e s ↔ f.1 ≠ e ∧ (f.1 ∩ s).Nonempty := by
  simp [meetCoins]

theorem mem_meetCoins_inr {e s : Finset V} {u : V} :
    (Sum.inr u : Coin H) ∈ meetCoins H e s ↔ u ∈ s := by
  simp [meetCoins]

theorem mem_hitCoinsOf_inl {e : Finset V} {f : {e // e ∈ H}} :
    (Sum.inl f : Coin H) ∈ hitCoinsOf H e ↔ (f.1 ∩ e).Nonempty := by
  simp [hitCoinsOf]

theorem mem_hitCoinsOf_inr {e : Finset V} {u : V} :
    (Sum.inr u : Coin H) ∈ hitCoinsOf H e ↔ u ∈ e := by
  simp [hitCoinsOf]

theorem meetCoins_subset_otherCoins {e s : Finset V} (hs : s ⊆ e) :
    meetCoins H e s ⊆ otherCoins H e := by
  intro c hc
  cases c with
  | inl f =>
    rw [mem_meetCoins_inl] at hc
    rw [otherCoins_eq_meetCoins, mem_meetCoins_inl]
    obtain ⟨hne, x, hx⟩ := hc
    exact ⟨hne, x, mem_inter.2 ⟨(mem_inter.1 hx).1, hs (mem_inter.1 hx).2⟩⟩
  | inr u =>
    rw [mem_meetCoins_inr] at hc
    rw [otherCoins_eq_meetCoins, mem_meetCoins_inr]
    exact hs hc

theorem hitCoinsOf_eq_insert {e : Finset V} (he : e ∈ H) (hne : e.Nonempty) :
    hitCoinsOf H e = insert (Sum.inl ⟨e, he⟩) (otherCoins H e) := by
  ext c
  cases c with
  | inl f =>
    rw [mem_hitCoinsOf_inl, mem_insert, otherCoins_eq_meetCoins, mem_meetCoins_inl]
    constructor
    · intro h
      by_cases hfe : f.1 = e
      · exact Or.inl (by rw [Sum.inl.injEq]; exact Subtype.ext hfe)
      · exact Or.inr ⟨hfe, h⟩
    · rintro (h | h)
      · rw [Sum.inl.injEq] at h
        subst h
        simpa using hne
      · exact h.2
  | inr u =>
    rw [mem_hitCoinsOf_inr, mem_insert, otherCoins_eq_meetCoins, mem_meetCoins_inr]
    simp

omit [DecidableEq V] in
theorem disjoint_inl_inr_map {A : Finset {e // e ∈ H}} {B : Finset V} :
    Disjoint (A.map (Function.Embedding.inl : {e // e ∈ H} ↪ Coin H))
      (B.map (Function.Embedding.inr : V ↪ Coin H)) := by
  rw [disjoint_left]
  intro c hc1 hc2
  obtain ⟨f, -, rfl⟩ := mem_map.1 hc1
  obtain ⟨u, -, hu⟩ := mem_map.1 hc2
  simp at hu

/-- **Total probability of the coins meeting part of an edge.** For a linear hypergraph with all
degrees at most `D`, an edge `e`, `s ⊆ e` and $0 \le p \le 1$,
$\sum_{c \in \mathrm{meetCoins}(e, s)} P(c) = \sum_{u \in s} \bigl(p (d_H(u) - 1) +
\mathrm{eqProb}(p, D - d_H(u))\bigr)$. -/
private theorem sum_meetCoins_prob (hH : IsLinear H) {e s : Finset V} (he : e ∈ H) (hs : s ⊆ e)
    {p D : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) :
    ∑ c ∈ meetCoins H e s, (coinProb H p D c : ℝ) =
      ∑ u ∈ s, (p * ((degree H u : ℝ) - 1) + eqProb p (D - degree H u)) := by
  rw [meetCoins, sum_union disjoint_inl_inr_map, sum_map, sum_map]
  simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, coinProb_inl hp,
    coinProb_inr hp (hD _)]
  rw [sum_const, card_attach_filter (fun f => f ≠ e ∧ (f ∩ s).Nonempty),
    card_filter_ne_inter_nonempty_of_subset hH he hs, nsmul_eq_mul, Nat.cast_sum, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [Nat.cast_sub (one_le_degree he (hs hu)), Nat.cast_one]
  ring

-- **Total probability of the coins meeting part of an edge, upper bound.** Under the hypotheses of
-- `sum_meetCoins_prob` with $p < 1$, $\sum_{c \in \mathrm{meetCoins}(e, s)} P(c) \le |s|\, p D$.
theorem sum_meetCoins_prob_le (hH : IsLinear H) {e s : Finset V} (he : e ∈ H) (hs : s ⊆ e)
    {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) :
    ∑ c ∈ meetCoins H e s, (coinProb H p D c : ℝ) ≤ s.card * (p * D) := by
  rw [sum_meetCoins_prob hH he hs ⟨hp0, hp1.le⟩ hD, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u _ => ?_
  have h := eqProb_le hp0 hp1 (by linarith [hD u] : 0 ≤ D - degree H u)
  nlinarith

-- **No coin meeting part of an edge fires.** Under the hypotheses of `sum_meetCoins_prob` with
-- $p < 1$, $\prod_{c \in \mathrm{meetCoins}(e, s)} (1 - P(c)) = (1 - p)^{|s| (D - 1)}$.
theorem prod_meetCoins (hH : IsLinear H) {e s : Finset V} (he : e ∈ H) (hs : s ⊆ e)
    {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) :
    ∏ c ∈ meetCoins H e s, (1 - (coinProb H p D c : ℝ)) =
      (1 - p) ^ ((s.card : ℝ) * (D - 1)) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  rw [meetCoins, prod_union disjoint_inl_inr_map, prod_map, prod_map]
  simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, coinProb_inl hp,
    coinProb_inr hp (hD _)]
  rw [prod_const, card_attach_filter (fun f => f ≠ e ∧ (f ∩ s).Nonempty),
    card_filter_ne_inter_nonempty_of_subset hH he hs]
  exact pow_sum_mul_prod_eqProb s (degree H) (fun u hu => one_le_degree he (hs hu)) D hp1

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
