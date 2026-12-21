/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting in finite linear hypergraphs

Elementary counting bounds for a linear hypergraph `H` on a finite vertex type with
`n = Fintype.card V` vertices, used throughout the proof of the Erdős–Faber–Lovász theorem
(D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618).

## Main results

* `IsLinear.sum_choose_two_le`: $\sum_{e \in H} \binom{|e|}{2} \le \binom{n}{2}$.
* `IsLinear.card_filter_mul_le`: at most $n(n-1)/(k(k-1))$ edges have at least $k$ vertices.
* `IsLinear.mul_le_card_add_choose_two`: if at least $t$ edges have at least $k$ vertices, then
  $tk \le n + \binom{t}{2}$.
* `IsLinear.card_filter_le_two_div`: the paper's bound (2.2), at most $2/\alpha$ edges have at
  least $\alpha n$ vertices, under the explicit hypothesis $2 + \alpha \le \alpha^2 n$.
* `IsLinear.degree_mul_le`: $d_H(v)(k-1) \le n - 1$ when every edge through $v$ has at least $k$
  vertices.
* `IsLinear.card_filter_ne_inter_nonempty`: the number of edges $f \ne e$ meeting an edge $e$
  is $\sum_{v \in e} (d_H(v) - 1)$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

/-- **Linear edges have disjoint vertex pairs.** In a linear hypergraph $H$, the families
$\binom{e}{2}$ of two-element subsets of the edges $e \in H$ are pairwise disjoint. -/
private theorem IsLinear.pairwiseDisjoint_powersetCard_two (hH : IsLinear H) :
    (H : Set (Finset V)).PairwiseDisjoint fun e => e.powersetCard 2 := by
  intro e he f hf hne
  rw [Function.onFun, Finset.disjoint_left]
  intro s hse hsf
  rw [Finset.mem_powersetCard] at hse hsf
  have h1 := Finset.card_le_card (Finset.subset_inter hse.1 hsf.1)
  have h2 := hH e he f hf hne
  omega

/-- **Pair count of a linear hypergraph.** Let $V$ be a finite type with $n = |V|$ elements, and let
$H$ be a linear hypergraph on $V$. Then $\sum_{e \in H} \binom{|e|}{2} \le \binom{n}{2}$: distinct
edges contain disjoint sets of vertex pairs.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
theorem IsLinear.sum_choose_two_le [Fintype V] (hH : IsLinear H) :
    ∑ e ∈ H, (#e).choose 2 ≤ (Fintype.card V).choose 2 := by
  calc ∑ e ∈ H, (#e).choose 2 = ∑ e ∈ H, #(e.powersetCard 2) := by
        simp only [Finset.card_powersetCard]
    _ = #(H.biUnion fun e => e.powersetCard 2) :=
        (Finset.card_biUnion hH.pairwiseDisjoint_powersetCard_two).symm
    _ ≤ #((Finset.univ : Finset V).powersetCard 2) :=
        Finset.card_le_card fun s hs => by
          obtain ⟨e, -, hs⟩ := Finset.mem_biUnion.1 hs
          exact Finset.mem_powersetCard.2
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.1 hs).2⟩
    _ = (Fintype.card V).choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- **Large edges, binomial form.** In a linear hypergraph $H$ on $n$ vertices, for every
$k \in \mathbb{N}$ the number $m$ of edges with at least $k$ vertices satisfies
$m \binom{k}{2} \le \binom{n}{2}$. -/
private theorem IsLinear.card_filter_mul_choose_two_le [Fintype V] (hH : IsLinear H) (k : ℕ) :
    #{e ∈ H | k ≤ #e} * k.choose 2 ≤ (Fintype.card V).choose 2 := by
  calc #{e ∈ H | k ≤ #e} * k.choose 2 = ∑ _e ∈ H with k ≤ #_e, k.choose 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ H with k ≤ #e, (#e).choose 2 :=
        Finset.sum_le_sum fun e he => Nat.choose_le_choose 2 (Finset.mem_filter.1 he).2
    _ ≤ _ := (hH.mono (Finset.filter_subset _ _)).sum_choose_two_le

private theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

/- **Few large edges.** Let $V$ be a finite type with $n = |V|$ elements, let $H$ be a linear
hypergraph on $V$ and let $k \in \mathbb{N}$. The number $m$ of edges of $H$ with at least $k$
vertices satisfies $m \cdot k(k-1) \le n(n-1)$. -/
theorem IsLinear.card_filter_mul_le [Fintype V] (hH : IsLinear H) (k : ℕ) :
    #{e ∈ H | k ≤ #e} * (k * (k - 1)) ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← two_mul_choose_two, ← two_mul_choose_two, mul_left_comm]
  exact Nat.mul_le_mul_left 2 (hH.card_filter_mul_choose_two_le k)

/-- **Bonferroni bound for linear hypergraphs.** If $S$ is a set of edges of a linear
hypergraph, then $\sum_{e \in S} |e| \le |\bigcup S| + \binom{|S|}{2}$. -/
private theorem IsLinear.sum_card_le_card_biUnion_add_choose_two (hH : IsLinear H)
    {S : Finset (Finset V)} (hS : S ⊆ H) :
    ∑ e ∈ S, #e ≤ #(S.biUnion id) + (#S).choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S haS ih =>
    have haH : a ∈ H := hS (Finset.mem_insert_self _ _)
    have ih' := ih fun x hx => hS (Finset.mem_insert_of_mem hx)
    have hinter : #(a ∩ S.biUnion id) ≤ #S := by
      rw [Finset.inter_biUnion]
      calc _ ≤ ∑ f ∈ S, #(a ∩ id f) := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ S, 1 := Finset.sum_le_sum fun f hf =>
            hH a haH f (hS (Finset.mem_insert_of_mem hf)) fun h => haS (h ▸ hf)
        _ = #S := by simp
    have hc : (#S + 1).choose 2 = (#S).choose 2 + #S := by
      simp only [Nat.choose_two_right, Nat.triangle_succ]
    have hu := Finset.card_union_add_card_inter a (S.biUnion id)
    rw [Finset.sum_insert haS, Finset.biUnion_insert, Finset.card_insert_of_notMem haS, hc]
    simp only [id] at hu hinter ⊢
    omega

/-- **Bonferroni bound, vertex form.** If $S$ is a set of edges of a linear hypergraph on $n$
vertices, then $\sum_{e \in S} |e| \le n + \binom{|S|}{2}$. -/
private theorem IsLinear.sum_card_le_card_add_choose_two [Fintype V] (hH : IsLinear H)
    {S : Finset (Finset V)} (hS : S ⊆ H) :
    ∑ e ∈ S, #e ≤ Fintype.card V + (#S).choose 2 := by
  have := hH.sum_card_le_card_biUnion_add_choose_two hS
  have := Finset.card_le_univ (S.biUnion id)
  omega

/- **Many large edges need many vertices.** Let $V$ be a finite type with $n = |V|$ elements, let
$H$ be a linear hypergraph on $V$ and let $k, t \in \mathbb{N}$. If at least $t$ edges of $H$ have
at least $k$ vertices each, then $tk \le n + \binom{t}{2}$. -/
theorem IsLinear.mul_le_card_add_choose_two [Fintype V] (hH : IsLinear H) {k t : ℕ}
    (ht : t ≤ #{e ∈ H | k ≤ #e}) : t * k ≤ Fintype.card V + t.choose 2 := by
  obtain ⟨S, hS, rfl⟩ := Finset.exists_subset_card_eq ht
  calc #S * k = ∑ _e ∈ S, k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ S, #e := Finset.sum_le_sum fun e he => (Finset.mem_filter.1 (hS he)).2
    _ ≤ _ := hH.sum_card_le_card_add_choose_two (hS.trans (Finset.filter_subset _ _))

/-- **Few huge edges** (Kang–Kelly–Kühn–Methuku–Osthus, inequality (2.2)). Let $V$ be a finite type
with $n = |V|$ elements, let $H$ be a linear hypergraph on $V$, and let $\alpha > 0$ be a real
number with $2 + \alpha \le \alpha^2 n$. Then at most $2/\alpha$ edges $e \in H$ satisfy
$|e| \ge \alpha n$. The paper states this for $1/n \ll \alpha < 1$; here the hypothesis
$2 + \alpha \le \alpha^2 n$ makes "$1/n \ll \alpha$" explicit, and $\alpha < 1$ is not needed.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (equation (2.2))][kang2023efl]. -/
theorem IsLinear.card_filter_le_two_div [Fintype V] (hH : IsLinear H) {α : ℝ} (hα : 0 < α)
    (hn : 2 + α ≤ α ^ 2 * Fintype.card V) :
    (#{e ∈ H | α * Fintype.card V ≤ #e} : ℝ) ≤ 2 / α := by
  set n := Fintype.card V
  by_contra hlt
  rw [not_le] at hlt
  set s := ⌊2 / α⌋₊
  have h2α : (0 : ℝ) ≤ 2 / α := by positivity
  have hs_le : (s : ℝ) * α ≤ 2 := (le_div_iff₀ hα).1 (Nat.floor_le h2α)
  have hs_lt : 2 < ((s : ℝ) + 1) * α := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one _)
  have ht : s + 1 ≤ #{e ∈ H | α * n ≤ #e} := (Nat.floor_lt h2α).2 hlt
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq ht
  have hsum := hH.sum_card_le_card_add_choose_two (hS.trans (Finset.filter_subset _ _))
  rw [hcard] at hsum
  have hsumR : ((s + 1 : ℕ) : ℝ) * (α * n) ≤ n + ((s + 1).choose 2 : ℕ) := by
    calc ((s + 1 : ℕ) : ℝ) * (α * n) = ∑ _e ∈ S, α * n := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ e ∈ S, (#e : ℝ) := Finset.sum_le_sum fun e he => (Finset.mem_filter.1 (hS he)).2
      _ = ((∑ e ∈ S, #e : ℕ) : ℝ) := (Nat.cast_sum S _).symm
      _ ≤ _ := by exact_mod_cast hsum
  rw [Nat.cast_choose_two] at hsumR
  push_cast at hsumR
  simp only [add_sub_cancel_right] at hsumR
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    rw [not_lt] at h
    nlinarith [sq_nonneg α]
  have hA : (n : ℝ) < ((s : ℝ) + 1) * s / 2 := by
    nlinarith [mul_lt_mul_of_pos_right hs_lt hnpos]
  have hB : (((s : ℝ) + 1) * α) * ((s : ℝ) * α) ≤ (2 + α) * 2 :=
    mul_le_mul (by linarith) hs_le (by positivity) (by positivity)
  nlinarith [mul_lt_mul_of_pos_left hA (pow_pos hα 2)]

/- **Degree bound.** Let $V$ be a finite type with $n = |V|$ elements, let $H$ be a linear
hypergraph on $V$, let $v \in V$, and let $k \in \mathbb{N}$ be such that every edge of $H$
containing $v$ has at least $k$ vertices. Then $d_H(v) \cdot (k - 1) \le n - 1$. -/
theorem IsLinear.degree_mul_le [Fintype V] (hH : IsLinear H) {v : V} {k : ℕ}
    (hk : ∀ e ∈ H, v ∈ e → k ≤ #e) : degree H v * (k - 1) ≤ Fintype.card V - 1 := by
  have hdisj : ((H.filter fun e => v ∈ e) : Set (Finset V)).PairwiseDisjoint
      fun e => e.erase v := by
    intro e he f hf hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwe hwf
    rw [Finset.mem_coe, Finset.mem_filter] at he hf
    have hsub : ({v, w} : Finset V) ⊆ e ∩ f := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.2 ⟨he.2, hf.2⟩
      · exact Finset.mem_inter.2 ⟨Finset.mem_of_mem_erase hwe, Finset.mem_of_mem_erase hwf⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair (Finset.ne_of_mem_erase hwe).symm] at h1
    have h2 := hH e he.1 f hf.1 hne
    omega
  calc degree H v * (k - 1) = ∑ _e ∈ H with v ∈ _e, (k - 1) := by
        rw [degree, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ H with v ∈ e, #(e.erase v) := Finset.sum_le_sum fun e he => by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.1 he).2]
        exact Nat.sub_le_sub_right
          (hk e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2) 1
    _ = #((H.filter fun e => v ∈ e).biUnion fun e => e.erase v) :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ #((Finset.univ : Finset V).erase v) := Finset.card_le_card fun w hw => by
        obtain ⟨e, -, hw⟩ := Finset.mem_biUnion.1 hw
        exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hw, Finset.mem_univ _⟩
    _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/- **Degree bound for edges with at least two vertices.** Let $V$ be a finite type with $n = |V|$
elements, and let $H$ be a linear hypergraph on $V$. Every vertex $v \in V$ lies in at most $n - 1$
edges of $H$ with at least two vertices: $d_{H'}(v) \le n - 1$ for $H' = \{e \in H : |e| \ge 2\}$.
-/
theorem IsLinear.degree_filter_two_le_card_le [Fintype V] (hH : IsLinear H) (v : V) :
    degree (H.filter fun e => 2 ≤ #e) v ≤ Fintype.card V - 1 := by
  simpa using (hH.mono (Finset.filter_subset (fun e => 2 ≤ #e) H)).degree_mul_le (v := v)
    (k := 2) fun e he _ => (Finset.mem_filter.1 he).2

/-- **Edges meeting an edge, upper bound.** For an edge $e$ of a finite hypergraph $H$, the
number of edges $f \ne e$ of $H$ with $f \cap e \ne \emptyset$ is at most
$\sum_{v \in e} (d_H(v) - 1)$. -/
private theorem card_filter_ne_inter_nonempty_le {e : Finset V} (he : e ∈ H) :
    #{f ∈ H | f ≠ e ∧ (f ∩ e).Nonempty} ≤ ∑ v ∈ e, (degree H v - 1) := by
  calc _ ≤ #(e.biUnion fun v => (H.filter fun f => v ∈ f).erase e) :=
        Finset.card_le_card fun f hf => by
          obtain ⟨hfH, hne, w, hw⟩ := Finset.mem_filter.1 hf
          rw [Finset.mem_inter] at hw
          exact Finset.mem_biUnion.2
            ⟨w, hw.2, Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hfH, hw.1⟩⟩⟩
    _ ≤ ∑ v ∈ e, #((H.filter fun f => v ∈ f).erase e) := Finset.card_biUnion_le
    _ = ∑ v ∈ e, (degree H v - 1) := Finset.sum_congr rfl fun v hv => by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨he, hv⟩), degree]

/- **Edges meeting an edge of a linear hypergraph.** Let $H$ be a linear hypergraph on a type $V$
and $e \in H$. The number of edges $f \in H$ with $f \ne e$ and $f \cap e \ne \emptyset$ equals
$\sum_{v \in e} (d_H(v) - 1)$. Every term is a natural number, since $v \in e \in H$ gives
$d_H(v) \ge 1$. -/
theorem IsLinear.card_filter_ne_inter_nonempty (hH : IsLinear H) {e : Finset V} (he : e ∈ H) :
    #{f ∈ H | f ≠ e ∧ (f ∩ e).Nonempty} = ∑ v ∈ e, (degree H v - 1) := by
  have hdisj : (e : Set V).PairwiseDisjoint fun v => (H.filter fun f => v ∈ f).erase e := by
    intro v hv w hw hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfv hfw
    rw [Finset.mem_erase, Finset.mem_filter] at hfv hfw
    have hsub : ({v, w} : Finset V) ⊆ f ∩ e := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.2 ⟨hfv.2.2, hv⟩
      · exact Finset.mem_inter.2 ⟨hfw.2.2, hw⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair hvw] at h1
    have h2 := hH f hfv.2.1 e he hfv.1
    omega
  have hset : H.filter (fun f => f ≠ e ∧ (f ∩ e).Nonempty) =
      e.biUnion fun v => (H.filter fun f => v ∈ f).erase e := by
    ext f
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hfH, hne, w, hw⟩
      rw [Finset.mem_inter] at hw
      exact ⟨w, hw.2, Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hfH, hw.1⟩⟩⟩
    · rintro ⟨w, hwe, hf⟩
      rw [Finset.mem_erase, Finset.mem_filter] at hf
      exact ⟨hf.2.1, hf.1, w, Finset.mem_inter.2 ⟨hf.2.2, hwe⟩⟩
  rw [hset, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun v hv => by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨he, hv⟩), degree]

end MathlibExt.Combinatorics.LinearHypergraph
