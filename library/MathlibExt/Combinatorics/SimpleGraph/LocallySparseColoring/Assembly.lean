/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LocallySparseColoring.RandomPartialColoring
public import MathlibExt.Probability.Combinatorics.LovaszLocalLemma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Colouring with the local lemma

The naive colouring procedure succeeds when, for every vertex `v` of degree at least `k`, the
colours on exactly two non-adjacent neighbours of `v` are not much fewer than their mean and the
spoiled colours of `v` are fewer than `τ`. The failure of this at `v` depends only on the states
of the vertices within distance two of `v`, so the symmetric Lovász local lemma
(`lovasz_local_lemma_symmetric_finite`) finds states for which it succeeds everywhere.

## Main results

* `exists_forall_notMem_of_dependsOn`: the symmetric local lemma for events on the uniform
  product space `V → α` that depend on given sets of coordinates.
* `colorable_of_params`: explicit numerical conditions under which a graph of maximum degree at
  most `Δ` whose neighbourhoods have many non-adjacent pairs is `k`-colourable.
-/

@[expose] public section

open Finset
open MathlibExt.Probability.Combinatorics.LovaszLocalLemma (lovasz_local_lemma_symmetric_finite)

namespace MathlibExt.Combinatorics.SimpleGraph.LocallySparse

/-- **Local lemma on the uniform product space.** Let $V$, $\alpha$ and $I$ be finite sets with
$\alpha$ nonempty. For each $i \in I$ let $B_i \subseteq V$ and let $A_i$ be a set of maps
$x : V \to \alpha$ such that whether $x \in A_i$ depends only on the restriction of $x$ to $B_i$.
Let $p \ge 0$ be real and $d \in \mathbb{N}$. Suppose that $\mathbb{P}[x \in A_i] \le p$ for
every $i$ when $x$ is a uniformly random map $V \to \alpha$, that for every $i$ at most $d$
indices $j \ne i$ have $B_i \cap B_j \ne \emptyset$, and that $e \, p \, (d + 1) \le 1$. Then
some map $x : V \to \alpha$ lies in no $A_i$.

This is the symmetric Lovász local lemma applied with the dependency graph in which $i$ and $j$
are adjacent when $B_i$ and $B_j$ meet.

Source: [N. Alon and J. H. Spencer, *The Probabilistic Method* (Corollary
5.1.2)][alon2016probabilistic] (not read; unverified). -/
theorem exists_forall_notMem_of_dependsOn {V α ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] (A : ι → Set (V → α))
    (B : ι → Finset V) (hA : ∀ i (x y : V → α), (∀ z ∈ B i, x z = y z) → (x ∈ A i ↔ y ∈ A i))
    (p : ℝ) (d : ℕ) (hp0 : 0 ≤ p) (hp : ∀ i, ∀ [DecidablePred (· ∈ A i)], uprob (· ∈ A i) ≤ p)
    (hdeg : ∀ i, (univ.filter fun j => j ≠ i ∧ ¬Disjoint (B i) (B j)).card ≤ d)
    (hExp : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) : ∃ x, ∀ i, x ∉ A i := by
  classical
  set c : ℝ := (Fintype.card (V → α) : ℝ)⁻¹ with hc
  have hcard : (0 : ℝ) < Fintype.card (V → α) := card_fun_pos
  let H : SimpleGraph ι := SimpleGraph.fromRel fun i j => ¬Disjoint (B i) (B j)
  have hsumP : ∀ (P : (V → α) → Prop) [DecidablePred P],
      ∑ ω : V → α, (if P ω then c else 0) = c * ∑ ω : V → α, (if P ω then (1 : ℝ) else 0) := by
    intro P _
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  have hdisj : ∀ i j, j ∉ insert i (H.neighborSet i) → Disjoint (B i) (B j) := by
    intro i j hj
    by_contra hcon
    apply hj
    by_cases hij : j = i
    · exact Or.inl hij
    · exact Or.inr ((H.mem_neighborSet i j).2
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm hij, Or.inl hcon⟩))
  have hpos := lovasz_local_lemma_symmetric_finite
    (fun _ : V → α => c) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, hc, mul_inv_cancel₀ hcard.ne']) A H p d hp0
    (by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun i => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine (card_le_card fun j hj => ?_).trans (hdeg i)
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj] at hj
      refine mem_filter.mpr ⟨mem_univ _, Ne.symm hj.1, ?_⟩
      rcases hj.2 with h | h
      · exact h
      · exact fun hd => h hd.symm)
    (by
      intro i
      rw [hsumP, sum_boole]
      refine le_trans (le_of_eq ?_) (hp i)
      unfold uprob
      rw [div_eq_inv_mul])
    (by
      intro i S hS
      have hdS : ∀ j ∈ S, Disjoint (B i) (B j) := fun j hj => hdisj i j (hS j hj)
      rw [hsumP, hsumP, hsumP]
      let f : (V → α) → ℝ := fun x => if x ∈ A i then 1 else 0
      let g : (V → α) → ℝ := fun x => if ∀ j ∈ S, x ∈ A j then 1 else 0
      have hf : DependsOn f (B i : Set V) := fun x y h => if_congr (hA i x y h) rfl rfl
      have hg : DependsOn g (⋃ j ∈ S, (B j : Set V)) := fun x y h => if_congr
        ⟨fun hx j hj => (hA j x y fun z hz => h z (Set.mem_biUnion hj hz)).1 (hx j hj),
          fun hy j hj => (hA j x y fun z hz => h z (Set.mem_biUnion hj hz)).2 (hy j hj)⟩ rfl rfl
      have hdT : Disjoint (B i : Set V) (⋃ j ∈ S, (B j : Set V)) := by
        rw [Set.disjoint_iUnion₂_right]
        exact fun j hj => Finset.disjoint_coe.mpr (hdS j hj)
      have key := sum_mul_mul_card_of_dependsOn hf hg hdT
      have hfg : ∀ x : V → α, (if x ∈ A i ∧ ∀ j ∈ S, x ∈ A j then (1 : ℝ) else 0) =
          f x * g x := fun x => by simp only [f, g]; split_ifs <;> simp_all
      rw [sum_congr rfl fun x _ => hfg x]
      have : c * (∑ x, f x * g x) = c * c * ((∑ x, f x * g x) * Fintype.card (V → α)) := by
        rw [hc]; field_simp
      rw [this, key]
      ring)
    hExp
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have h0 : ∑ ω : V → α, (if ∀ i, ω ∉ A i then c else 0) = 0 :=
    sum_eq_zero fun ω _ => ite_eq_right fun h => by
      obtain ⟨i, hi⟩ := hcon ω
      exact h i hi
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- **Vertices within distance two.** For a vertex $v$ of a finite simple graph $G$, the set of
-- vertices $y$ such that some neighbour $w$ of $v$ has $y = w$ or $y$ adjacent to $w$. It contains
-- $v$ exactly when $v$ has a neighbour.
def ball2 (v : V) : Finset V :=
  (G.neighborFinset v).biUnion fun w => insert w (G.neighborFinset w)

variable {G}

theorem mem_ball2_of_adj {v w : V} (h : G.Adj v w) : w ∈ ball2 G v :=
  mem_biUnion.mpr ⟨w, (G.mem_neighborFinset _ _).2 h, mem_insert_self _ _⟩

theorem mem_ball2_of_adj_adj {v w y : V} (h : G.Adj v w) (h' : G.Adj w y) : y ∈ ball2 G v :=
  mem_biUnion.mpr ⟨w, (G.mem_neighborFinset _ _).2 h,
    mem_insert_of_mem ((G.mem_neighborFinset _ _).2 h')⟩

theorem twiceColors_congr {k N : ℕ} (hkN : k ≤ N) (v : V) {x y : V → Fin N}
    (h : ∀ z ∈ ball2 G v, x z = y z) : twiceColors G hkN v x = twiceColors G hkN v y := by
  have aux : ∀ x y : V → Fin N, (∀ z ∈ ball2 G v, x z = y z) →
      twiceColors G hkN v x ⊆ twiceColors G hkN v y := by
    intro x y h c hc
    obtain ⟨p, hp, h1, h2, h3⟩ := (mem_filter.mp hc).2
    have hp' := mem_nonAdjPairs.mp hp
    refine mem_filter.mpr ⟨mem_univ _, p, hp, ?_, ?_, fun z hz hz1 hz2 => ?_⟩
    · rw [← h _ (mem_ball2_of_adj hp'.1)]; exact h1
    · rw [← h _ (mem_ball2_of_adj hp'.2.1)]; exact h2
    · rw [← h _ (mem_ball2_of_adj ((G.mem_neighborFinset _ _).1 hz))]; exact h3 z hz hz1 hz2
  exact Subset.antisymm (aux x y h) (aux y x fun z hz => (h z hz).symm)

theorem spoiledColors_congr {k N : ℕ} (hkN : k ≤ N) (v : V) {x y : V → Fin N}
    (h : ∀ z ∈ ball2 G v, x z = y z) : spoiledColors G hkN v x = spoiledColors G hkN v y := by
  have aux : ∀ x y : V → Fin N, (∀ z ∈ ball2 G v, x z = y z) →
      spoiledColors G hkN v x ⊆ spoiledColors G hkN v y := by
    intro x y h c hc
    obtain ⟨q, hq, h1, h2, h3⟩ := (mem_filter.mp hc).2
    obtain ⟨hq1, hadj, -⟩ := mem_witnessTriples.mp hq
    have hq1' := mem_nonAdjPairs.mp hq1
    refine mem_filter.mpr ⟨mem_univ _, q, hq, ?_, ?_, ?_⟩
    · rw [← h _ (mem_ball2_of_adj hq1'.1)]; exact h1
    · rw [← h _ (mem_ball2_of_adj hq1'.2.1)]; exact h2
    · rw [← h _ (mem_ball2_of_adj_adj hq1'.1 hadj)]; exact h3
  exact Subset.antisymm (aux x y h) (aux y x fun z hz => (h z hz).symm)

theorem card_ball2_le {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) (v : V) :
    (ball2 G v).card ≤ Δ * (Δ + 1) := by
  have hdeg : ∀ w, G.degree w ≤ Δ := fun w => (G.degree_le_maxDegree w).trans hΔ
  calc (ball2 G v).card ≤ ∑ w ∈ G.neighborFinset v, (insert w (G.neighborFinset w)).card :=
        card_biUnion_le
    _ ≤ ∑ _w ∈ G.neighborFinset v, (Δ + 1) := by
        refine sum_le_sum fun w _ => (card_insert_le _ _).trans ?_
        rw [G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (hdeg w) 1
    _ = G.degree v * (Δ + 1) := by rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
    _ ≤ Δ * (Δ + 1) := Nat.mul_le_mul_right _ (hdeg v)

-- At most `Δ² (Δ + 1)²` vertices `u ≠ v` have a vertex within distance two of both `u`
-- and `v`.
private theorem card_filter_not_disjoint_ball2_le {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) (v : V) :
    (univ.filter fun u => u ≠ v ∧ ¬Disjoint (ball2 G v) (ball2 G u)).card ≤
      Δ ^ 2 * (Δ + 1) ^ 2 := by
  have hdeg : ∀ w, G.degree w ≤ Δ := fun w => (G.degree_le_maxDegree w).trans hΔ
  have hin : ∀ y, (univ.filter fun u => y ∈ ball2 G u).card ≤ (Δ + 1) * Δ := by
    intro y
    have hsub : (univ.filter fun u => y ∈ ball2 G u) ⊆
        (insert y (G.neighborFinset y)).biUnion fun w => G.neighborFinset w := by
      intro u hu
      obtain ⟨w, hw, hyw⟩ := mem_biUnion.mp (mem_filter.mp hu).2
      rw [mem_biUnion]
      refine ⟨w, ?_, (G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hw).symm⟩
      rcases mem_insert.mp hyw with rfl | hyw
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).2
          ((G.mem_neighborFinset _ _).1 hyw).symm)
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ w ∈ insert y (G.neighborFinset y), (G.neighborFinset w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ insert y (G.neighborFinset y), Δ := sum_le_sum fun w _ => by
          rw [G.card_neighborFinset_eq_degree]; exact hdeg w
      _ ≤ (Δ + 1) * Δ := by
          rw [sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((card_insert_le _ _).trans ?_)
          rw [G.card_neighborFinset_eq_degree]
          exact Nat.add_le_add_right (hdeg y) 1
  have hsub : (univ.filter fun u => u ≠ v ∧ ¬Disjoint (ball2 G v) (ball2 G u)) ⊆
      (ball2 G v).biUnion fun y => univ.filter fun u => y ∈ ball2 G u := by
    intro u hu
    obtain ⟨y, hyv, hyu⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2.2
    exact mem_biUnion.mpr ⟨y, hyv, mem_filter.mpr ⟨mem_univ _, hyu⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ y ∈ ball2 G v, (univ.filter fun u => y ∈ ball2 G u).card := card_biUnion_le
    _ ≤ ∑ _y ∈ ball2 G v, (Δ + 1) * Δ := sum_le_sum fun y _ => hin y
    _ = (ball2 G v).card * ((Δ + 1) * Δ) := by rw [sum_const, smul_eq_mul]
    _ ≤ Δ * (Δ + 1) * ((Δ + 1) * Δ) := Nat.mul_le_mul_right _ (card_ball2_le hΔ v)
    _ = Δ ^ 2 * (Δ + 1) ^ 2 := by ring

/-- **The naive colouring procedure with explicit parameters.** Let $G$ be a finite simple graph
of maximum degree at most $\Delta$, let $k, m \ge 1$ and $\tau$ be natural numbers with
$\Delta \le m k$, and let $L$ and $t > 0$ be reals. Suppose that every vertex $v$ of degree at
least $k$ has at least $L$ ordered pairs of distinct non-adjacent neighbours. Put
$q = 1 / (m k)$ and suppose that
$$\Delta + t + \tau < k + \frac{L k (q^2 - \Delta q^3)}{2} + 1$$
and
$$e \left(e^{-t^2 / (2 (\Delta + 1))} + \frac{(k \Delta^3 q^3)^{\tau}}{\tau!}\right)
\left(\Delta^2 (\Delta + 1)^2 + 1\right) \le 1.$$
Then $G$ has a proper colouring with $k$ colours.

The proof is one round of the naive colouring procedure: random colouring with activation
probability $1 / m$, colours kept on vertices without conflicts, then greedy completion.

Source: [M. Molloy and B. Reed, *Graph Colouring and the Probabilistic Method* (Chapter
10)][molloy2002graph] (not read; unverified). -/
theorem colorable_of_params {Δ k m τ : ℕ} {L t : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hΔ : G.maxDegree ≤ Δ) (hNΔ : (Δ : ℝ) ≤ ((m * k : ℕ) : ℝ))
    (hNE : ∀ v, k ≤ G.degree v → L ≤ (nonAdjPairs G v).card) (ht : 0 < t)
    (hsave : (Δ : ℝ) + t + τ < k + L * k * (((m * k : ℕ) : ℝ)⁻¹ ^ 2 -
      Δ * ((m * k : ℕ) : ℝ)⁻¹ ^ 3) / 2 + 1)
    (hLLL : Real.exp 1 * (Real.exp (-t ^ 2 / (2 * (Δ + 1))) +
      (k * Δ ^ 3 * ((m * k : ℕ) : ℝ)⁻¹ ^ 3) ^ τ / τ.factorial) *
        ((Δ : ℝ) ^ 2 * (Δ + 1) ^ 2 + 1) ≤ 1) :
    G.Colorable k := by
  classical
  set N := m * k with hN
  have : NeZero N := ⟨(Nat.mul_pos hm hk).ne'⟩
  have hkN : k ≤ N := Nat.le_mul_of_pos_left k hm
  set q : ℝ := (N : ℝ)⁻¹ with hq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.mul_pos hm hk)
  have hq0 : 0 ≤ q := by positivity
  have hdeg : ∀ v, G.degree v ≤ Δ := fun v => (G.degree_le_maxDegree v).trans hΔ
  let Ev : V → ℝ := fun v => uexp fun x : V → Fin N => ((twiceColors G hkN v x).card : ℝ)
  let A : V → Set (V → Fin N) := fun v => {x | k ≤ G.degree v ∧
      (((twiceColors G hkN v x).card : ℝ) ≤ Ev v - t ∨ τ ≤ (spoiledColors G hkN v x).card)}
  set p := Real.exp (-t ^ 2 / (2 * (Δ + 1))) + (k * Δ ^ 3 * q ^ 3) ^ τ / τ.factorial with hp
  have hp0 : 0 ≤ p := by positivity
  obtain ⟨x, hx⟩ := exists_forall_notMem_of_dependsOn A (ball2 G)
    (fun v x y h => by
      simp only [A, Set.mem_ofPred_eq, twiceColors_congr hkN v h, spoiledColors_congr hkN v h])
    p (Δ ^ 2 * (Δ + 1) ^ 2) hp0
    (by
      intro v _
      by_cases hkv : k ≤ G.degree v
      · have hW : ((witnessTriples G v).card : ℝ) ≤ Δ ^ 3 := by
          exact_mod_cast card_witnessTriples_le v hΔ
        have hD := uprob_card_spoiledColors_ge_le G hkN v τ
        have hfac : (0 : ℝ) < τ.factorial := by exact_mod_cast τ.factorial_pos
        have hD' : uprob (fun x : V → Fin N => τ ≤ (spoiledColors G hkN v x).card) ≤
            (k * Δ ^ 3 * q ^ 3) ^ τ / τ.factorial := by
          rw [le_div_iff₀ hfac]
          refine hD.trans (pow_le_pow_left₀ (by positivity) ?_ τ)
          gcongr
        have hT := uprob_card_twiceColors_le G hkN v ht
        have hexp : Real.exp (-t ^ 2 / (2 * (G.degree v + 1))) ≤
            Real.exp (-t ^ 2 / (2 * (Δ + 1))) := by
          rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
          gcongr
          exact_mod_cast hdeg v
        calc uprob (· ∈ A v)
            ≤ uprob (fun x : V → Fin N => ((twiceColors G hkN v x).card : ℝ) ≤
                (uexp fun x : V → Fin N => ((twiceColors G hkN v x).card : ℝ)) - t ∨
                τ ≤ (spoiledColors G hkN v x).card) := uprob_mono fun x hx => hx.2
          _ ≤ _ := uprob_or_le _ _
          _ ≤ p := add_le_add (hT.trans hexp) hD'
      · calc uprob (· ∈ A v) = 0 := by
              unfold uprob
              rw [filter_false_of_mem fun x _ hx => hkv hx.1]
              simp
          _ ≤ p := hp0)
    (fun v => by simpa only [ne_comm (a := v)] using card_filter_not_disjoint_ball2_le hΔ v)
    (by push_cast; exact hLLL)
  refine colorable_of_repeatedColors (retained G k x) (isPartialColoring_retained G x)
    fun v _ => ?_
  by_cases hkv : k ≤ G.degree v
  swap
  · omega
  have hxv := hx v
  simp only [A, Set.mem_ofPred_eq, not_and, not_or, not_le] at hxv
  obtain ⟨hT, hD⟩ := hxv hkv
  have hqN : q * N = 1 := inv_mul_cancel₀ hNpos.ne'
  have e1 : q ^ 2 - Δ * q ^ 3 = q ^ 3 * ((N : ℝ) - Δ) := by
    have : q ^ 3 * (N : ℝ) = q ^ 2 := by
      rw [pow_succ, mul_assoc, hqN, mul_one]
    rw [mul_sub, this]
    ring
  have hX : 0 ≤ q ^ 2 - Δ * q ^ 3 := by
    rw [e1]
    exact mul_nonneg (pow_nonneg hq0 3) (by linarith)
  have hdv : (G.degree v : ℝ) ≤ Δ := by exact_mod_cast hdeg v
  have hXY : q ^ 2 - Δ * q ^ 3 ≤ q ^ 2 - G.degree v * q ^ 3 := by
    nlinarith [pow_nonneg hq0 3]
  have hE : L * k * (q ^ 2 - Δ * q ^ 3) / 2 ≤ Ev v := by
    refine le_trans ?_ (uexp_card_twiceColors_ge G hkN v)
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have h1 : L * k ≤ (nonAdjPairs G v).card * k :=
      mul_le_mul_of_nonneg_right (hNE v hkv) hk0
    have h2 : L * k * (q ^ 2 - Δ * q ^ 3) ≤
        (nonAdjPairs G v).card * k * (q ^ 2 - G.degree v * q ^ 3) :=
      mul_le_mul h1 hXY hX (by positivity)
    linarith
  have hD' : ((spoiledColors G hkN v x).card : ℝ) + 1 ≤ τ := by exact_mod_cast hD
  have hsav : ((twiceColors G hkN v x).card : ℝ) ≤
      (repeatedColors G (retained G k x) v).card + (spoiledColors G hkN v x).card := by
    exact_mod_cast card_twiceColors_le G hkN v x
  have : (G.degree v : ℝ) < k + (repeatedColors G (retained G k x) v).card := by
    simp only [Ev] at hT
    linarith
  exact_mod_cast this

end MathlibExt.Combinatorics.SimpleGraph.LocallySparse
