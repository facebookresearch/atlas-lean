/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeEdges.Pairing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

/-!
# Useful pairs of edges in linear hypergraphs with large edges

Counting lemmas for linear hypergraphs and Proposition 5.5 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023),
537–618: two intersecting edges of size at most `k` in an `n`-vertex linear hypergraph whose edges
all have size at least about `√n`, where `(k - 1)² + k + 1 ≤ n ≤ k² + k + 1`, have at most `n - 2`
common neighbours, provided one of them is smaller than `k` or few small edges pass through their
common vertex.

The lower bound `(1 - δ) √n` on edge sizes enters here only through its consequence
`999 k ≤ 1000 |g| + 999` (that is, `|g| ≥ 0.999 (k - 1)`) for every edge `g`.

## Main results

* `IsLinear.eq_of_mem_inter`: two distinct edges of a linear hypergraph share at most one vertex.
* `IsLinear.sum_card_sub_one_le_of_forall_mem`: the edges through a vertex `w` cover disjoint
  sets of other vertices.
* `IsLinear.card_commonNeighbors_le`: `|N(e) ∩ N(f)| ≤ (|e| - 1)(|f| - 1) + (d(w) - 2)`.
* `IsLinear.card_commonNeighbors_add_two_le`: Proposition 5.5 of the paper, with explicit
  constants.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

-- In a linear hypergraph, two vertices `v, w` that lie in two distinct edges `e, f` are equal.
theorem IsLinear.eq_of_mem_inter {H : Finset (Finset V)} (hH : IsLinear H) {e f : Finset V}
    (he : e ∈ H) (hf : f ∈ H) (hef : e ≠ f) {v w : V} (hve : v ∈ e) (hvf : v ∈ f) (hwe : w ∈ e)
    (hwf : w ∈ f) : v = w :=
  card_le_one.1 (hH e he f hf hef) v (mem_inter.2 ⟨hve, hvf⟩) w (mem_inter.2 ⟨hwe, hwf⟩)

-- **Edges through a vertex in a linear hypergraph.** If every edge of `G ⊆ H` contains the
-- vertex `w` and `g \ {w} ⊆ Y` for each `g ∈ G`, then $\sum_{g \in G} (|g| - 1) \le |Y|$.
theorem IsLinear.sum_card_sub_one_le_of_forall_mem {H : Finset (Finset V)} (hH : IsLinear H)
    {G : Finset (Finset V)} (hG : G ⊆ H) {w : V} (hw : ∀ g ∈ G, w ∈ g) (Y : Finset V)
    (hY : ∀ g ∈ G, g.erase w ⊆ Y) : ∑ g ∈ G, (#g - 1) ≤ #Y := by
  have hdisj : (G : Set (Finset V)).PairwiseDisjoint fun g => g.erase w := by
    intro g hg g' hg' hne
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    rw [mem_erase] at hv hv'
    exact hv.1 (hH.eq_of_mem_inter (hG hg) (hG hg') hne hv.2 hv'.2 (hw g hg) (hw g' hg'))
  calc ∑ g ∈ G, (#g - 1) = ∑ g ∈ G, #(g.erase w) :=
        sum_congr rfl fun g hg => (card_erase_of_mem (hw g hg)).symm
    _ = #(G.biUnion fun g => g.erase w) := (card_biUnion hdisj).symm
    _ ≤ #Y := card_le_card (biUnion_subset.2 hY)

-- **Common neighbours of two intersecting edges.** In a linear hypergraph `H`, if `e ≠ f` are
-- edges with `w ∈ e ∩ f`, then $|N(e) \cap N(f)| \le (|e| - 1)(|f| - 1) + |G_w|$, where $G_w$ is
-- the set of edges of `H` other than `e, f` that contain `w`.
theorem IsLinear.card_commonNeighbors_le {H : Finset (Finset V)} (hH : IsLinear H) {e f : Finset V}
    (he : e ∈ H) (hf : f ∈ H) (hef : e ≠ f) {w : V} (hwe : w ∈ e) (hwf : w ∈ f) :
    #(commonNeighbors H e f) ≤
      (#e - 1) * (#f - 1) + #(H.filter fun g => w ∈ g ∧ g ≠ e ∧ g ≠ f) := by
  set Gw := H.filter fun g => w ∈ g ∧ g ≠ e ∧ g ≠ f
  set T := ((e.erase w) ×ˢ (f.erase w)).biUnion fun p => H.filter fun g => p.1 ∈ g ∧ p.2 ∈ g
  have hsub : commonNeighbors H e f ⊆ Gw ∪ T := by
    intro g hg
    simp only [commonNeighbors, mem_filter] at hg
    obtain ⟨hgH, hge, hgf, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hg
    rw [mem_inter] at hu hv
    rw [mem_union]
    by_cases hwg : w ∈ g
    · exact Or.inl (mem_filter.2 ⟨hgH, hwg, hge, hgf⟩)
    · refine Or.inr (mem_biUnion.2 ⟨(u, v), ?_, mem_filter.2 ⟨hgH, hu.1, hv.1⟩⟩)
      exact mem_product.2 ⟨mem_erase.2 ⟨fun h => hwg (h ▸ hu.1), hu.2⟩,
        mem_erase.2 ⟨fun h => hwg (h ▸ hv.1), hv.2⟩⟩
  have hT : #T ≤ (#e - 1) * (#f - 1) := by
    calc #T ≤ ∑ p ∈ (e.erase w) ×ˢ (f.erase w), #(H.filter fun g => p.1 ∈ g ∧ p.2 ∈ g) :=
          card_biUnion_le
      _ ≤ ∑ p ∈ (e.erase w) ×ˢ (f.erase w), 1 := by
          refine sum_le_sum fun p hp => card_le_one.2 fun g hg g' hg' => ?_
          rw [mem_product, mem_erase, mem_erase] at hp
          rw [mem_filter] at hg hg'
          have hp12 : p.1 ≠ p.2 := fun h =>
            hp.1.1 (hH.eq_of_mem_inter he hf hef hp.1.2 (h ▸ hp.2.2) hwe hwf)
          by_contra hne
          exact hp12 (hH.eq_of_mem_inter hg.1 hg'.1 hne hg.2.1 hg'.2.1 hg.2.2 hg'.2.2)
      _ = (#e - 1) * (#f - 1) := by
          rw [sum_const, card_product, card_erase_of_mem hwe, card_erase_of_mem hwf]
          simp
  calc #(commonNeighbors H e f) ≤ #(Gw ∪ T) := card_le_card hsub
    _ ≤ #Gw + #T := card_union_le _ _
    _ ≤ (#e - 1) * (#f - 1) + #Gw := by omega

private lemma arith_part_one (k d n : ℤ) (hk : 1000 ≤ k) (hn : n ≤ k * k + k + 1)
    (h : d * (999 * k - 1999) ≤ 1000 * (n - 1)) : d ≤ 2 * k - 2 := by
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_lt_mul_of_pos_right hc (show (0 : ℤ) < 999 * k - 1999 by linarith)]

private lemma arith_part_two (k n a b S₁ S₂ : ℤ) (hk : 1000 ≤ k) (hn : k * k + 2 ≤ n + k)
    (ha' : a ≤ 400) (h₁ : a * (999 * k - 1999) ≤ 1000 * S₁)
    (h₂ : b * (k - 1) ≤ S₂) (h₃ : S₁ + S₂ + (2 * k - 1) ≤ n) :
    (k - 1) * (k - 1) + a + b + 2 ≤ n := by
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_lt_mul_of_pos_left hc (show (0 : ℤ) < k - 1 by linarith),
    mul_nonneg (show (0 : ℤ) ≤ k - 2 by linarith) (show (0 : ℤ) ≤ n + k - k * k - 2 by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 400 - a by linarith) (show (0 : ℤ) ≤ k + 999 by linarith)]

variable [Fintype V]

/-- **Useful pairs among edges of size at most $k$** (Kang–Kelly–Kühn–Methuku–Osthus,
Proposition 5.5), with explicit constants. Let $H$ be a linear hypergraph on a finite vertex set
$V$ with $n = |V|$, and let $k \ge 1000$ be a natural number with
$(k-1)^2 + k + 1 \le n \le k^2 + k + 1$. Suppose that every edge $g \in H$ satisfies
$999 k \le 1000 |g| + 999$, that is, $|g| \ge \tfrac{999}{1000}(k - 1)$. Let $e \ne f$ be edges of
$H$ with $|e| \le k$ and $|f| \le k$, and let $w \in e \cap f$. If $|e| < k$, or $|f| < k$, or at
most $400$ edges $g \in H$ with $|g| < k$ contain $w$, then

$$|N_H(e) \cap N_H(f)| + 2 \le n,$$

where $N_H(e) \cap N_H(f)$ is the set of edges of $H$ other than $e$ and $f$ that meet both $e$
and $f$. So $\{e, f\}$ is a useful pair.

The paper assumes $|g| \ge (1 - \delta)\sqrt{n}$ for every edge $g$, with
$0 < 1/n_0 \ll \delta \ll 1$ and $n \ge n_0$, and allows up to $1/(3\delta)$ edges of size at most
$k - 1$ through $w$; this version replaces the edge-size assumption by the bound
$999 k \le 1000 |g| + 999$ and fixes the constants.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.5)][kang2023efl]. -/
theorem IsLinear.card_commonNeighbors_add_two_le {H : Finset (Finset V)} (hH : IsLinear H)
    {n k : ℕ} (hcard : Fintype.card V = n) (hk : 1000 ≤ k) (hn₁ : k * k + 2 ≤ n + k)
    (hn₂ : n ≤ k * k + k + 1) (hmin : ∀ g ∈ H, 999 * k ≤ 1000 * #g + 999) {e f : Finset V}
    (he : e ∈ H) (hf : f ∈ H) (hef : e ≠ f) (hek : #e ≤ k) (hfk : #f ≤ k) {w : V} (hwe : w ∈ e)
    (hwf : w ∈ f) (hsmall : #e < k ∨ #f < k ∨ #(H.filter fun g => w ∈ g ∧ #g < k) ≤ 400) :
    #(commonNeighbors H e f) + 2 ≤ n := by
  set G := H.filter fun g => w ∈ g ∧ g ≠ e ∧ g ≠ f with hG_def
  have hCN := hH.card_commonNeighbors_le he hf hef hwe hwf
  rw [← hG_def] at hCN
  have hGH : G ⊆ H := filter_subset _ _
  have hGw : ∀ g ∈ G, w ∈ g := fun g hg => (mem_filter.1 hg).2.1
  have hn2 : 2 ≤ n := by have := Nat.le_mul_self k; omega
  have hlow : ∀ g ∈ H, 999 * k - 1999 ≤ 1000 * (#g - 1) := fun g hg => by
    have := hmin g hg; omega
  have part1 : (#e - 1) * (#f - 1) ≤ (k - 2) * (k - 1) → #(commonNeighbors H e f) + 2 ≤ n := by
    intro hX
    have hstar := hH.sum_card_sub_one_le_of_forall_mem hGH hGw (univ.erase w)
      fun g _ => erase_subset_erase w (subset_univ g)
    rw [card_erase_of_mem (mem_univ w), card_univ, hcard] at hstar
    have hsum : #G * (999 * k - 1999) ≤ 1000 * ∑ g ∈ G, (#g - 1) := by
      rw [mul_sum]
      have := card_nsmul_le_sum G (fun g => 1000 * (#g - 1)) (999 * k - 1999)
        fun g hg => hlow g (hGH hg)
      simpa [mul_comm] using this
    have hd : #G ≤ 2 * k - 2 := by
      have h0 : #G * (999 * k - 1999) ≤ 1000 * (n - 1) := hsum.trans (by omega)
      have h1 : ((#G * (999 * k - 1999) : ℕ) : ℤ) ≤ ((1000 * (n - 1) : ℕ) : ℤ) := by
        exact_mod_cast h0
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1999 ≤ 999 * k by omega),
        Nat.cast_sub (show 1 ≤ n by omega)] at h1
      push_cast at h1
      have := arith_part_one k #G n (by exact_mod_cast hk) (by exact_mod_cast hn₂) h1
      omega
    have hP : (k - 2) * (k - 1) + 2 * k ≤ n := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
      nlinarith [hn₁]
    generalize (k - 2) * (k - 1) = P at hX hP
    generalize (#e - 1) * (#f - 1) = X at hX hCN
    omega
  rcases hsmall with h | h | h
  · exact part1 (Nat.mul_le_mul (by omega) (by omega))
  · exact part1 (by rw [mul_comm (k - 2)]; exact Nat.mul_le_mul (by omega) (by omega))
  by_cases hek' : #e < k
  · exact part1 (Nat.mul_le_mul (by omega) (by omega))
  by_cases hfk' : #f < k
  · exact part1 (by rw [mul_comm (k - 2)]; exact Nat.mul_le_mul (by omega) (by omega))
  have hek'' : #e = k := by omega
  have hfk'' : #f = k := by omega
  set Gs := G.filter fun g => #g < k with hGs_def
  set Gb := G.filter fun g => ¬#g < k with hGb_def
  have hsplitcard : #Gs + #Gb = #G := card_filter_add_card_filter_not _
  have hsplitsum : ∑ g ∈ Gs, (#g - 1) + ∑ g ∈ Gb, (#g - 1) = ∑ g ∈ G, (#g - 1) :=
    sum_filter_add_sum_filter_not _ _ _
  have hGs : #Gs ≤ 400 := by
    refine (card_le_card fun g hg => ?_).trans h
    simp only [hGs_def, hG_def, mem_filter] at hg ⊢
    exact ⟨hg.1.1, hg.1.2.1, hg.2⟩
  have hY : ∀ g ∈ G, g.erase w ⊆ univ \ (e ∪ f) := by
    intro g hg v hv
    rw [mem_erase] at hv
    obtain ⟨hgH, -, hge, hgf⟩ := mem_filter.1 hg
    simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
    exact ⟨fun hve => hv.1 (hH.eq_of_mem_inter hgH he hge hv.2 hve (hGw g hg) hwe),
      fun hvf => hv.1 (hH.eq_of_mem_inter hgH hf hgf hv.2 hvf (hGw g hg) hwf)⟩
  have hstar := hH.sum_card_sub_one_le_of_forall_mem hGH hGw _ hY
  have hYcard : #(univ \ (e ∪ f)) + (2 * k - 1) = n := by
    have hint : #(e ∩ f) = 1 :=
      le_antisymm (hH e he f hf hef) (card_pos.2 ⟨w, mem_inter.2 ⟨hwe, hwf⟩⟩)
    have hun := card_union_add_card_inter e f
    have hle : #(e ∪ f) ≤ n := hcard ▸ card_le_univ _
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard]
    omega
  have hS₁ : #Gs * (999 * k - 1999) ≤ 1000 * ∑ g ∈ Gs, (#g - 1) := by
    rw [mul_sum]
    have := card_nsmul_le_sum Gs (fun g => 1000 * (#g - 1)) (999 * k - 1999)
      fun g hg => hlow g (hGH (filter_subset _ _ hg))
    simpa [mul_comm] using this
  have hS₂ : #Gb * (k - 1) ≤ ∑ g ∈ Gb, (#g - 1) := by
    have := card_nsmul_le_sum Gb (fun g => #g - 1) (k - 1) fun g hg => by
      have := (mem_filter.1 hg).2; omega
    simpa using this
  have hmain : (k - 1) * (k - 1) + #Gs + #Gb + 2 ≤ n := by
    have h₁ : ((#Gs * (999 * k - 1999) : ℕ) : ℤ) ≤ ((1000 * ∑ g ∈ Gs, (#g - 1) : ℕ) : ℤ) := by
      exact_mod_cast hS₁
    have h₂ : ((#Gb * (k - 1) : ℕ) : ℤ) ≤ ((∑ g ∈ Gb, (#g - 1) : ℕ) : ℤ) := by
      exact_mod_cast hS₂
    have h₃ : ((∑ g ∈ Gs, (#g - 1) + ∑ g ∈ Gb, (#g - 1) + (2 * k - 1) : ℕ) : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast (show _ ≤ n by omega)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1999 ≤ 999 * k by omega)] at h₁
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega)] at h₂
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (show 1 ≤ 2 * k by omega)] at h₃
    push_cast at h₁ h₂ h₃
    have := arith_part_two k n #Gs #Gb (∑ g ∈ Gs, ((#g - 1 : ℕ) : ℤ))
      (∑ g ∈ Gb, ((#g - 1 : ℕ) : ℤ)) (by exact_mod_cast hk) (by exact_mod_cast hn₁)
      (by exact_mod_cast hGs) h₁ h₂ h₃
    zify [show 1 ≤ k by omega]
    linarith
  rw [hek'', hfk''] at hCN
  generalize (k - 1) * (k - 1) = P at hCN hmain
  omega

end MathlibExt.Combinatorics.LinearHypergraph
