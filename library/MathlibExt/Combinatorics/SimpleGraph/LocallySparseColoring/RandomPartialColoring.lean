/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LocallySparseColoring.Greedy
public import MathlibExt.Combinatorics.SimpleGraph.LocallySparseColoring.UniformProduct

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The random partial colouring of the naive colouring procedure

Every vertex `w` of a graph `G` picks a uniformly random state `x w ∈ Fin N`. A state below `k`
is a colour; a vertex is *activated* when its state is a colour, and it *keeps* its colour when
no neighbour picked the same state. The kept colours form a partial proper colouring
`retained G k x` with colours in `Fin k`. This is the naive colouring procedure of M. Molloy and
B. Reed, *Graph Colouring and the Probabilistic Method*, Springer, 2002, Chapter 10
(not read; unverified), in which each vertex is activated only with probability `k / N`.

For a vertex `v` we count two sets of colours:

* `twiceColors G hkN v x`: the colours `c` that appear on exactly two neighbours `w₁, w₂` of `v`,
  which are non-adjacent;
* `spoiledColors G hkN v x`: the colours `c` with a witness triple `(w₁, w₂, u)`: `w₁, w₂` are
  non-adjacent neighbours of `v`, `u` is a neighbour of `w₁` other than `w₂`, and all three
  picked `c`.

A colour of the first set that is not in the second is kept on both of its vertices, so it is
repeated around `v` (`card_twiceColors_le`). The first set has a large mean
(`uexp_card_twiceColors_ge`) and bounded differences (`uprob_card_twiceColors_le`); the second
is large only if many disjoint witness triples occur (`uprob_card_spoiledColors_ge_le`).
-/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.SimpleGraph.LocallySparse

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {k N : ℕ}

-- **Kept colours.** Let $G$ be a finite simple graph on $V$, let $k, N \in \mathbb{N}$, and
-- let every vertex $w$ pick a state $x(w) \in \{0, \dots, N - 1\}$. The vertex $w$ keeps the
-- colour $x(w)$ when $x(w) < k$ and no neighbour of $w$ picked the same state; otherwise $w$ is
-- uncoloured. This gives a partial colouring of $G$ with $k$ colours.
def retained (k : ℕ) (x : V → Fin N) (w : V) : Option (Fin k) :=
  if h : (x w : ℕ) < k ∧ ∀ u ∈ G.neighborFinset w, x u ≠ x w then some ⟨x w, h.1⟩ else none

-- **Non-adjacent pairs of neighbours.** For a vertex $v$ of a finite simple graph $G$, the set
-- of ordered pairs $(w_1, w_2)$ of distinct neighbours of $v$ that are not adjacent to each
-- other.
def nonAdjPairs (v : V) : Finset (V × V) :=
  (G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2

-- **Witness triples.** For a vertex $v$ of a finite simple graph $G$, the set of triples
-- $(w_1, w_2, u)$ such that $(w_1, w_2)$ is an ordered pair of distinct non-adjacent neighbours of
-- $v$ and $u$ is a neighbour of $w_1$ other than $w_2$; $u = v$ is allowed.
def witnessTriples (v : V) : Finset ((V × V) × V) :=
  (nonAdjPairs G v ×ˢ univ).filter fun q => G.Adj q.1.1 q.2 ∧ q.2 ≠ q.1.2

variable (hkN : k ≤ N)

-- **Colours on exactly two non-adjacent neighbours.** Let $G$ be a finite simple graph, $v$ a
-- vertex, $k \le N$, and let every vertex $w$ have a state $x(w) \in \{0, \dots, N - 1\}$. The set
-- of colours $c \in \{0, \dots, k - 1\}$ such that some ordered pair $(w_1, w_2)$ of distinct
-- non-adjacent neighbours of $v$ has $x(w_1) = x(w_2) = c$ and no other neighbour $y$ of $v$ has
-- $x(y) = c$.
def twiceColors (v : V) (x : V → Fin N) : Finset (Fin k) :=
  univ.filter fun c => ∃ p ∈ nonAdjPairs G v, x p.1 = Fin.castLE hkN c ∧
    x p.2 = Fin.castLE hkN c ∧ ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 →
      x y ≠ Fin.castLE hkN c

-- **Spoiled colours.** Let $G$ be a finite simple graph, $v$ a vertex, $k \le N$, and let
-- every vertex $w$ have a state $x(w) \in \{0, \dots, N - 1\}$. The set of colours
-- $c \in \{0, \dots, k - 1\}$ such that $x(w_1) = x(w_2) = x(u) = c$ for some witness triple
-- $(w_1, w_2, u)$ of $v$: an ordered pair $(w_1, w_2)$ of distinct non-adjacent neighbours of $v$
-- and a neighbour $u$ of $w_1$ other than $w_2$.
def spoiledColors (v : V) (x : V → Fin N) : Finset (Fin k) :=
  univ.filter fun c => ∃ q ∈ witnessTriples G v, x q.1.1 = Fin.castLE hkN c ∧
    x q.1.2 = Fin.castLE hkN c ∧ x q.2 = Fin.castLE hkN c

variable {G}

theorem mem_nonAdjPairs {v : V} {p : V × V} :
    p ∈ nonAdjPairs G v ↔ G.Adj v p.1 ∧ G.Adj v p.2 ∧ p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2 := by
  simp [nonAdjPairs, and_assoc]

theorem mem_witnessTriples {v : V} {q : (V × V) × V} :
    q ∈ witnessTriples G v ↔ q.1 ∈ nonAdjPairs G v ∧ G.Adj q.1.1 q.2 ∧ q.2 ≠ q.1.2 := by
  simp [witnessTriples]

theorem card_nonAdjPairs_le (v : V) : (nonAdjPairs G v).card ≤ G.degree v ^ 2 := by
  calc (nonAdjPairs G v).card ≤ (G.neighborFinset v ×ˢ G.neighborFinset v).card :=
        card_filter_le _ _
    _ = G.degree v ^ 2 := by rw [card_product, G.card_neighborFinset_eq_degree, sq]

theorem card_witnessTriples_le (v : V) {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) :
    (witnessTriples G v).card ≤ Δ ^ 3 := by
  have hdeg : ∀ w, G.degree w ≤ Δ := fun w => (G.degree_le_maxDegree w).trans hΔ
  have hsub : witnessTriples G v ⊆
      (nonAdjPairs G v).biUnion fun p => (G.neighborFinset p.1).map
        ⟨fun u => (p, u), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    intro q hq
    rw [mem_witnessTriples] at hq
    simp only [mem_biUnion, mem_map]
    exact ⟨q.1, hq.1, q.2, by simpa using hq.2.1, rfl⟩
  calc (witnessTriples G v).card
      ≤ ∑ p ∈ nonAdjPairs G v, ((G.neighborFinset p.1).map
          ⟨fun u => (p, u), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ nonAdjPairs G v, Δ :=
        sum_le_sum fun p _ => by rw [card_map, G.card_neighborFinset_eq_degree]; exact hdeg _
    _ = (nonAdjPairs G v).card * Δ := by rw [sum_const, smul_eq_mul]
    _ ≤ Δ ^ 2 * Δ := Nat.mul_le_mul_right _ ((card_nonAdjPairs_le v).trans
        (Nat.pow_le_pow_left (hdeg v) 2))
    _ = Δ ^ 3 := by ring

variable (G)

-- The kept colours form a partial proper colouring.
theorem isPartialColoring_retained (x : V → Fin N) : IsPartialColoring G (retained G k x) := by
  intro u w huw c hu hw
  unfold retained at hu hw
  by_cases h1 : (x u : ℕ) < k ∧ ∀ y ∈ G.neighborFinset u, x y ≠ x u
  · by_cases h2 : (x w : ℕ) < k ∧ ∀ y ∈ G.neighborFinset w, x y ≠ x w
    · rw [dite_eq_left h1] at hu
      rw [dite_eq_left h2] at hw
      simp only [Option.some.injEq, Fin.ext_iff] at hu hw
      exact h2.2 u ((G.mem_neighborFinset w u).2 huw.symm) (Fin.ext (by omega))
    · rw [dite_eq_right h2] at hw
      simp at hw
  · rw [dite_eq_right h1] at hu
    simp at hu

-- **Colours saved around a vertex.** Let $G$ be a finite simple graph, $v$ a vertex,
-- $k \le N$, and let every vertex $w$ have a state $x(w) \in \{0, \dots, N - 1\}$; the vertex $w$
-- keeps the colour $x(w)$ when $x(w) < k$ and no neighbour of $w$ has state $x(w)$. Let $T(v)$ be
-- the set of colours $c < k$ such that some ordered pair $(w_1, w_2)$ of distinct non-adjacent
-- neighbours of $v$ has $x(w_1) = x(w_2) = c$ and no other neighbour of $v$ has state $c$; let
-- $D(v)$ be the set of colours $c < k$ with $x(w_1) = x(w_2) = x(u) = c$ for some such pair
-- $(w_1, w_2)$ and some neighbour $u \ne w_2$ of $w_1$; and let $R(v)$ be the set of colours kept
-- on at least two neighbours of $v$. Then
-- $$|T(v)| \le |R(v)| + |D(v)|.$$
theorem card_twiceColors_le (v : V) (x : V → Fin N) :
    (twiceColors G hkN v x).card ≤
      (repeatedColors G (retained G k x) v).card + (spoiledColors G hkN v x).card := by
  refine (card_le_card fun c hc => ?_).trans (card_union_le _ _)
  rw [mem_union]
  by_cases hsp : c ∈ spoiledColors G hkN v x
  · exact Or.inr hsp
  left
  obtain ⟨p, hp, h1, h2, -⟩ := (mem_filter.mp hc).2
  have hp' := mem_nonAdjPairs.mp hp
  have hp'' : (p.2, p.1) ∈ nonAdjPairs G v :=
    mem_nonAdjPairs.mpr ⟨hp'.2.1, hp'.1, hp'.2.2.1.symm, fun h => hp'.2.2.2 h.symm⟩
  -- each of the two vertices keeps its colour
  have keep : ∀ a b, (a, b) ∈ nonAdjPairs G v → x a = Fin.castLE hkN c →
      x b = Fin.castLE hkN c → retained G k x a = some c := by
    intro a b hab ha hb
    have hret : ∀ u ∈ G.neighborFinset a, x u ≠ x a := by
      intro u hu hxu
      have hadj : G.Adj a u := (G.mem_neighborFinset a u).1 hu
      have hub : u ≠ b := by
        rintro rfl
        exact (mem_nonAdjPairs.mp hab).2.2.2 hadj
      exact hsp (mem_filter.mpr ⟨mem_univ _, ((a, b), u),
        mem_witnessTriples.mpr ⟨hab, hadj, hub⟩, ha, hb, hxu.trans ha⟩)
    have hlt : (x a : ℕ) < k := by rw [ha, Fin.val_castLE]; exact c.isLt
    unfold retained
    rw [dite_eq_left ⟨hlt, hret⟩]
    exact congrArg some (Fin.ext (by simp only [ha, Fin.val_castLE]))
  have k1 := keep p.1 p.2 hp h1 h2
  have k2 := keep p.2 p.1 hp'' h2 h1
  simp only [repeatedColors, mem_filter, mem_univ, true_and]
  have hsub : ({p.1, p.2} : Finset V) ⊆
      (G.neighborFinset v).filter fun u => retained G k x u = some c := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 hp'.1, k1⟩
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 hp'.2.1, k2⟩
  calc 2 = ({p.1, p.2} : Finset V).card := (card_pair hp'.2.2.1).symm
    _ ≤ _ := card_le_card hsub

-- **Disjoint witness triples are unlikely.** Let $G$ be a finite simple graph, $v$ a vertex,
-- $1 \le N$, $k \le N$ and $\tau \in \mathbb{N}$, and let every vertex pick a state in
-- $\{0, \dots, N - 1\}$ independently and uniformly at random. Let $W(v)$ be the number of witness
-- triples $(w_1, w_2, u)$ of $v$: $(w_1, w_2)$ an ordered pair of distinct non-adjacent neighbours
-- of $v$ and $u$ a neighbour of $w_1$ other than $w_2$. Let $D(v)$ be the set of colours $c < k$
-- such that all three vertices of some witness triple of $v$ have state $c$. Then
-- $$\mathbb{P}\big[|D(v)| \ge \tau\big] \cdot \tau! \le
--   \left(\frac{k \, W(v)}{N^3}\right)^{\tau}.$$
theorem uprob_card_spoiledColors_ge_le [NeZero N] (v : V) (τ : ℕ) :
    uprob (fun x : V → Fin N => τ ≤ (spoiledColors G hkN v x).card) * τ.factorial ≤
      (k * (witnessTriples G v).card * ((N : ℝ)⁻¹) ^ 3) ^ τ := by
  classical
  let S : Fin k × ((V × V) × V) → Set V := fun w => {w.2.1.1, w.2.1.2, w.2.2}
  let E : Fin k × ((V × V) × V) → (V → Fin N) → Prop := fun w x =>
    x w.2.1.1 = Fin.castLE hkN w.1 ∧ x w.2.1.2 = Fin.castLE hkN w.1 ∧
      x w.2.2 = Fin.castLE hkN w.1
  have hE : ∀ w ∈ (univ : Finset (Fin k)) ×ˢ witnessTriples G v, DependsOn (E w) (S w) := by
    intro w _ x y hxy
    simp only [E, S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy ⊢
    rw [hxy _ (Or.inl rfl), hxy _ (Or.inr (Or.inl rfl)), hxy _ (Or.inr (Or.inr rfl))]
  have h := uprob_mul_factorial_le_of_disjoint_witnesses (univ ×ˢ witnessTriples G v) S E hE τ
    (fun x => τ ≤ (spoiledColors G hkN v x).card) (by
      intro x hx
      set D := spoiledColors G hkN v x
      let e : Fin τ → Fin k := fun j => D.orderEmbOfFin rfl (Fin.castLE hx j)
      have he : ∀ j, e j ∈ D := fun j => D.orderEmbOfFin_mem rfl _
      have hwit : ∀ j, ∃ q ∈ witnessTriples G v, x q.1.1 = Fin.castLE hkN (e j) ∧
          x q.1.2 = Fin.castLE hkN (e j) ∧ x q.2 = Fin.castLE hkN (e j) :=
        fun j => (mem_filter.mp (he j)).2
      choose q hq hq1 hq2 hq3 using hwit
      refine ⟨fun j => (e j, q j), ?_, ?_, ?_, ?_⟩
      · intro j j' hjj'
        have h1 : e j = e j' := congrArg Prod.fst hjj'
        have := (D.orderEmbOfFin rfl).injective h1
        exact Fin.castLE_injective _ this
      · intro j
        exact mem_product.mpr ⟨mem_univ _, hq j⟩
      · intro j j' hjj'
        have hne : e j ≠ e j' := fun h =>
          hjj' (Fin.castLE_injective _ ((D.orderEmbOfFin rfl).injective h))
        rw [Set.disjoint_left]
        intro y hy hy'
        have hc : ∀ i, y ∈ S (e i, q i) → x y = Fin.castLE hkN (e i) := by
          intro i hi
          simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
          rcases hi with rfl | rfl | rfl
          · exact hq1 i
          · exact hq2 i
          · exact hq3 i
        exact hne (Fin.castLE_injective _ ((hc j hy).symm.trans (hc j' hy')))
      · intro j
        exact ⟨hq1 j, hq2 j, hq3 j⟩)
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [sum_product]
  have hterm : ∀ c : Fin k, ∀ q ∈ witnessTriples G v, uprob (E (c, q)) = ((N : ℝ)⁻¹) ^ 3 := by
    intro c q hq
    obtain ⟨hq1, hadj, hne⟩ := mem_witnessTriples.mp hq
    have hne12 := (mem_nonAdjPairs.mp hq1).2.2.1
    have h3 : ({q.1.1, q.1.2, q.2} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_pair hne.symm]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne12, G.ne_of_adj hadj⟩
    rw [uprob_congr (Q := fun x : V → Fin N => ∀ i ∈ ({q.1.1, q.1.2, q.2} : Finset V),
      x i = (fun _ => Fin.castLE hkN c) i) (fun x => by simp [E]),
      uprob_forall_eq, h3, Fintype.card_fin]
  rw [sum_congr rfl fun c _ => sum_congr rfl (hterm c), sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- Pointwise: each pair `p` and colour `c` contribute at most the indicator that `p` is the
pair of the only two neighbours of `v` coloured `c`, by a one-term Bonferroni bound. -/
private theorem term_le_indicator (v : V) (x : V → Fin N) (p : V × V) (c : Fin k) :
    ((if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c then (1 : ℝ) else 0) -
      ∑ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
        if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧ x y = Fin.castLE hkN c
        then (1 : ℝ) else 0) ≤
      if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
        ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 → x y ≠ Fin.castLE hkN c
      then 1 else 0 := by
  have hnn : 0 ≤ ∑ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
      (if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧ x y = Fin.castLE hkN c
        then (1 : ℝ) else 0) := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hA : x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c
  · by_cases hG : ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 → x y ≠ Fin.castLE hkN c
    · have hG' : x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
          ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 → x y ≠ Fin.castLE hkN c :=
        ⟨hA.1, hA.2, hG⟩
      rw [ite_eq_left hA, ite_eq_left hG']
      linarith
    · simp only [not_forall, not_not] at hG
      obtain ⟨y, hy, hy1, hy2, hxy⟩ := hG
      have hone : (1 : ℝ) ≤ ∑ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
          (if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧ x y = Fin.castLE hkN c
            then (1 : ℝ) else 0) := by
        have := single_le_sum (f := fun y => if x p.1 = Fin.castLE hkN c ∧
            x p.2 = Fin.castLE hkN c ∧ x y = Fin.castLE hkN c then (1 : ℝ) else 0)
          (s := (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2))
          (fun _ _ => by split_ifs <;> norm_num) (a := y) (mem_filter.mpr ⟨hy, hy1, hy2⟩)
        simpa [hA, hxy] using this
      rw [ite_eq_left hA]
      have : (0 : ℝ) ≤ if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
          ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 → x y ≠ Fin.castLE hkN c
          then 1 else 0 := by split_ifs <;> norm_num
      linarith
  · rw [ite_eq_right hA]
    have : (0 : ℝ) ≤ if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
        ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 → x y ≠ Fin.castLE hkN c
        then 1 else 0 := by split_ifs <;> norm_num
    linarith

/-- Pointwise: the pairs and colours with `p` the only two neighbours of `v` coloured `c`
number at most twice the colours on exactly two non-adjacent neighbours. -/
private theorem sum_indicator_le (v : V) (x : V → Fin N) :
    ∑ p ∈ nonAdjPairs G v, ∑ c : Fin k,
      (if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
        ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 → x y ≠ Fin.castLE hkN c
      then (1 : ℝ) else 0) ≤ 2 * (twiceColors G hkN v x).card := by
  classical
  set Gd : V × V → Fin k → Prop := fun p c => x p.1 = Fin.castLE hkN c ∧
    x p.2 = Fin.castLE hkN c ∧
      ∀ y ∈ G.neighborFinset v, y ≠ p.1 → y ≠ p.2 → x y ≠ Fin.castLE hkN c with hGd
  set s := (nonAdjPairs G v ×ˢ (univ : Finset (Fin k))).filter fun pc => Gd pc.1 pc.2
  have hsum : ∑ p ∈ nonAdjPairs G v, ∑ c : Fin k, (if Gd p c then (1 : ℝ) else 0) =
      s.card := by
    rw [← sum_product' (f := fun p c => if Gd p c then (1 : ℝ) else 0), sum_boole]
  have himg : s.image Prod.snd ⊆ twiceColors G hkN v x := by
    intro c hc
    obtain ⟨⟨p, c'⟩, hpc, rfl⟩ := mem_image.mp hc
    obtain ⟨hpc1, hpc2⟩ := mem_filter.mp hpc
    exact mem_filter.mpr ⟨mem_univ _, p, (mem_product.mp hpc1).1, hpc2⟩
  have hfib : ∀ c ∈ s.image Prod.snd, (s.filter fun pc => pc.2 = c).card ≤ 2 := by
    intro c hc
    obtain ⟨⟨⟨a, b⟩, c'⟩, hpc, rfl⟩ := mem_image.mp hc
    obtain ⟨hpc1, ha, hb, hothers⟩ := mem_filter.mp hpc
    have hab := mem_nonAdjPairs.mp (mem_product.mp hpc1).1
    refine (card_le_card (t := {((a, b), c'), ((b, a), c')}) ?_).trans (card_le_two)
    rintro ⟨⟨p1, p2⟩, c''⟩ hpc'
    obtain ⟨hpcs, hc''⟩ := mem_filter.mp hpc'
    obtain ⟨hq1, hp1, hp2, -⟩ := mem_filter.mp hpcs
    simp only at hc'' hp1 hp2
    subst hc''
    have hq' := mem_nonAdjPairs.mp (mem_product.mp hq1).1
    simp only at hq'
    have mem_ab : ∀ y, G.Adj v y → x y = Fin.castLE hkN c'' → y = a ∨ y = b := by
      intro y hy hxy
      by_contra hne
      simp only [not_or] at hne
      exact hothers y ((G.mem_neighborFinset _ _).2 hy) hne.1 hne.2 hxy
    rcases mem_ab p1 hq'.1 hp1 with rfl | rfl <;> rcases mem_ab p2 hq'.2.1 hp2 with rfl | rfl
    · exact absurd rfl hq'.2.2.1
    · simp
    · simp
    · exact absurd rfl hq'.2.2.1
  have hcard : s.card ≤ 2 * (s.image Prod.snd).card := card_le_mul_card_image s 2 hfib
  rw [hsum]
  have := (hcard.trans (Nat.mul_le_mul_left 2 (card_le_card himg)))
  exact_mod_cast this

-- **Mean of the colours on exactly two non-adjacent neighbours.** Let $G$ be a finite simple
-- graph, $v$ a vertex of degree $d(v)$, and $1 \le N$, $k \le N$; let every vertex pick a state in
-- $\{0, \dots, N - 1\}$ independently and uniformly at random. Let $P(v)$ be the number of ordered
-- pairs of distinct non-adjacent neighbours of $v$, and $T(v)$ the set of colours $c < k$ such that
-- some such pair $(w_1, w_2)$ has both states equal to $c$ and no other neighbour of $v$ has
-- state $c$. Then
-- $$\frac{P(v) \, k \, (N^{-2} - d(v) N^{-3})}{2} \le \mathbb{E}\,|T(v)|.$$
theorem uexp_card_twiceColors_ge [NeZero N] (v : V) :
    (nonAdjPairs G v).card * k * (((N : ℝ)⁻¹) ^ 2 - G.degree v * ((N : ℝ)⁻¹) ^ 3) / 2 ≤
      uexp fun x : V → Fin N => ((twiceColors G hkN v x).card : ℝ) := by
  classical
  set q : ℝ := (N : ℝ)⁻¹
  have hq : 0 ≤ q := by positivity
  -- pointwise lower bound by pair counts
  have hpt : ∀ x : V → Fin N,
      (∑ p ∈ nonAdjPairs G v, ∑ c : Fin k,
        ((if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c then (1 : ℝ) else 0) -
          ∑ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
            if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
              x y = Fin.castLE hkN c then (1 : ℝ) else 0)) / 2 ≤
        ((twiceColors G hkN v x).card : ℝ) := by
    intro x
    have h1 := sum_le_sum fun p (_ : p ∈ nonAdjPairs G v) => sum_le_sum fun c
      (_ : c ∈ (univ : Finset (Fin k))) => term_le_indicator (G := G) hkN v x p c
    have h2 := sum_indicator_le (G := G) hkN v x
    linarith
  refine le_trans ?_ (uexp_mono hpt)
  rw [show (fun x : V → Fin N => (∑ p ∈ nonAdjPairs G v, ∑ c : Fin k,
        ((if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c then (1 : ℝ) else 0) -
          ∑ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
            if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
              x y = Fin.castLE hkN c then (1 : ℝ) else 0)) / 2) =
      fun x => (2 : ℝ)⁻¹ * (∑ p ∈ nonAdjPairs G v, ∑ c : Fin k,
        ((if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c then (1 : ℝ) else 0) -
          ∑ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
            if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c ∧
              x y = Fin.castLE hkN c then (1 : ℝ) else 0)) from
      funext fun x => by ring]
  rw [uexp_const_mul, uexp_sum]
  simp only [uexp_sum, uexp_sub]
  -- each pair and colour
  have hpair : ∀ p ∈ nonAdjPairs G v, ∀ c : Fin k,
      q ^ 2 - G.degree v * q ^ 3 ≤
        uexp (fun x : V → Fin N =>
          if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c then (1 : ℝ) else 0) -
        ∑ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
          uexp (fun x : V → Fin N => if x p.1 = Fin.castLE hkN c ∧
            x p.2 = Fin.castLE hkN c ∧ x y = Fin.castLE hkN c then (1 : ℝ) else 0) := by
    intro p hp c
    have hp' := mem_nonAdjPairs.mp hp
    have h2 : uexp (fun x : V → Fin N =>
        if x p.1 = Fin.castLE hkN c ∧ x p.2 = Fin.castLE hkN c then (1 : ℝ) else 0) = q ^ 2 := by
      rw [← uprob_eq_uexp, uprob_congr (Q := fun x : V → Fin N =>
        ∀ i ∈ ({p.1, p.2} : Finset V), x i = (fun _ => Fin.castLE hkN c) i)
        (fun x => by simp), uprob_forall_eq, card_pair hp'.2.2.1, Fintype.card_fin]
    have h3 : ∀ y ∈ (G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2),
        uexp (fun x : V → Fin N => if x p.1 = Fin.castLE hkN c ∧
          x p.2 = Fin.castLE hkN c ∧ x y = Fin.castLE hkN c then (1 : ℝ) else 0) = q ^ 3 := by
      intro y hy
      obtain ⟨-, hy1, hy2⟩ := mem_filter.mp hy
      have hc3 : ({p.1, p.2, y} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_pair (Ne.symm hy2)]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hp'.2.2.1, Ne.symm hy1⟩
      rw [← uprob_eq_uexp, uprob_congr (Q := fun x : V → Fin N =>
        ∀ i ∈ ({p.1, p.2, y} : Finset V), x i = (fun _ => Fin.castLE hkN c) i)
        (fun x => by simp), uprob_forall_eq, hc3, Fintype.card_fin]
    rw [h2, sum_congr rfl h3, sum_const, nsmul_eq_mul]
    have hcard : ((((G.neighborFinset v).filter (fun y => y ≠ p.1 ∧ y ≠ p.2)).card : ℕ) : ℝ) ≤
        G.degree v := by
      exact_mod_cast (card_filter_le _ _).trans (G.card_neighborFinset_eq_degree v).le
    have : 0 ≤ q ^ 3 := by positivity
    nlinarith
  have hsum := sum_le_sum fun p hp => sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin k))) =>
    hpair p hp c
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- **Lower tail of the colours on exactly two non-adjacent neighbours.** Let $G$ be a finite
simple graph, $v$ a vertex of degree $d(v)$, and $1 \le N$, $k \le N$; let every vertex $w$ pick
a state $x(w) \in \{0, \dots, N - 1\}$ independently and uniformly at random. Let $T(v)$ be the
set of colours $c < k$ such that some ordered pair $(w_1, w_2)$ of distinct non-adjacent
neighbours of $v$ has $x(w_1) = x(w_2) = c$ and no other neighbour of $v$ has state $c$. Then
for every real $t > 0$,
$$\mathbb{P}\big[|T(v)| \le \mathbb{E}\,|T(v)| - t\big] \le
\exp\Big(-\frac{t^2}{2 (d(v) + 1)}\Big).$$
Derived here from McDiarmid's inequality: changing one state changes $|T(v)|$ by at most $2$,
and only the states of neighbours of $v$ matter. -/
theorem uprob_card_twiceColors_le [NeZero N] (v : V) {t : ℝ} (ht : 0 < t) :
    uprob (fun x : V → Fin N => ((twiceColors G hkN v x).card : ℝ) ≤
      (uexp fun x : V → Fin N => ((twiceColors G hkN v x).card : ℝ)) - t) ≤
      Real.exp (-t ^ 2 / (2 * (G.degree v + 1))) := by
  classical
  set c : V → ℝ := fun i => if i ∈ insert v (G.neighborFinset v) then 2 else 0
  have hsub : ∀ (i : V) (x y : V → Fin N), (∀ j, j ≠ i → x j = y j) →
      (twiceColors G hkN v x).card ≤ (twiceColors G hkN v y).card + 2 := by
    intro i x y hxy
    have hT : twiceColors G hkN v x ⊆ twiceColors G hkN v y ∪
        ((univ.filter fun c : Fin k => x i = Fin.castLE hkN c) ∪
          univ.filter fun c : Fin k => y i = Fin.castLE hkN c) := by
      intro c hc
      by_cases hci : x i = Fin.castLE hkN c ∨ y i = Fin.castLE hkN c
      · rcases hci with h | h <;> simp [h]
      simp only [not_or] at hci
      apply mem_union_left
      obtain ⟨p, hp, h1, h2, h3⟩ := (mem_filter.mp hc).2
      have hp1 : p.1 ≠ i := by rintro rfl; exact hci.1 h1
      have hp2 : p.2 ≠ i := by rintro rfl; exact hci.1 h2
      refine mem_filter.mpr ⟨mem_univ _, p, hp, (hxy _ hp1) ▸ h1, (hxy _ hp2) ▸ h2, ?_⟩
      intro z hz hz1 hz2
      by_cases hzi : z = i
      · subst hzi
        exact hci.2
      · rw [← hxy z hzi]
        exact h3 z hz hz1 hz2
    have hone : ∀ a : Fin N, (univ.filter fun c : Fin k => a = Fin.castLE hkN c).card ≤ 1 := by
      intro a
      refine card_le_one.mpr fun c₁ h₁ c₂ h₂ => ?_
      exact Fin.castLE_injective _ ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    have := (card_le_card hT).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add (hone _) (hone _))) _))
    omega
  have hindep : ∀ (i : V) (x y : V → Fin N), (∀ j, j ≠ i → x j = y j) →
      i ∉ G.neighborFinset v → twiceColors G hkN v x = twiceColors G hkN v y := by
    intro i x y hxy hi
    have hagree : ∀ z ∈ G.neighborFinset v, x z = y z := fun z hz =>
      hxy z (by rintro rfl; exact hi hz)
    ext c
    simp only [twiceColors, mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨p, hp, h1, h2, h3⟩ <;>
      have hp' := mem_nonAdjPairs.mp hp
    · refine ⟨p, hp, ?_, ?_, fun z hz hz1 hz2 => ?_⟩
      · rw [← hagree _ ((G.mem_neighborFinset _ _).2 hp'.1)]; exact h1
      · rw [← hagree _ ((G.mem_neighborFinset _ _).2 hp'.2.1)]; exact h2
      · rw [← hagree _ hz]; exact h3 z hz hz1 hz2
    · refine ⟨p, hp, ?_, ?_, fun z hz hz1 hz2 => ?_⟩
      · rw [hagree _ ((G.mem_neighborFinset _ _).2 hp'.1)]; exact h1
      · rw [hagree _ ((G.mem_neighborFinset _ _).2 hp'.2.1)]; exact h2
      · rw [hagree _ hz]; exact h3 z hz hz1 hz2
  have h := uprob_le_uexp_sub_le (fun x : V → Fin N => ((twiceColors G hkN v x).card : ℝ)) c
    (fun i => by simp only [c]; split_ifs <;> norm_num) (by
      intro i x y hxy
      by_cases hi : i ∈ G.neighborFinset v
      · have h1 := hsub i x y hxy
        have h2 := hsub i y x fun j hj => (hxy j hj).symm
        have hi' := (G.mem_neighborFinset v i).1 hi
        have hc : c i = 2 := by simp [c, hi']
        rw [hc, abs_le]
        constructor
        · have : ((twiceColors G hkN v y).card : ℝ) ≤ (twiceColors G hkN v x).card + 2 := by
            exact_mod_cast h2
          linarith
        · have : ((twiceColors G hkN v x).card : ℝ) ≤ (twiceColors G hkN v y).card + 2 := by
            exact_mod_cast h1
          linarith
      · rw [hindep i x y hxy hi, sub_self, abs_zero]
        simp only [c]
        split_ifs <;> norm_num) ht
  refine h.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  have hvN : v ∉ G.neighborFinset v := by simp
  have hcs : ∑ i, c i ^ 2 = 4 * (G.degree v + 1) := by
    have hc2 : ∀ i, c i ^ 2 = if i ∈ insert v (G.neighborFinset v) then (4 : ℝ) else 0 :=
      fun i => by simp only [c]; split_ifs <;> norm_num
    rw [sum_congr rfl fun i _ => hc2 i, sum_ite_mem, univ_inter, sum_const,
      card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    push_cast
    ring
  rw [hcs]
  have : (0 : ℝ) < G.degree v + 1 := by positivity
  field_simp
  ring

end MathlibExt.Combinatorics.SimpleGraph.LocallySparse
