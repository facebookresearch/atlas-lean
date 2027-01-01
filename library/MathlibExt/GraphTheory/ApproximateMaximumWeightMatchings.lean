/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Basic.NNReal.Basic

/-!
# Bounded integer weights and exactness of sufficiently accurate approximations

For a finite simple graph with `n` vertices and integer edge weights in `{0, …, N}`,
every matching has weight at most `n * N / 2`. A `(1 - ε)`-approximate maximum weight
matching is optimal if `ε < 2 / (n * N)`.

This module defines `matchingWeight` (total weight of a subgraph) and
`IsApproximateMaximumWeightMatching` (`(1 - ε)`-approximate maximum weight matching),
and proves `integer_weight_approximation_is_optimal` (bounded weights and exactness).
Every matching has at most `n / 2` edges since `IsMatching.toEdge` is two-to-one
(each edge has two endpoints), so its weight is at most `n * N / 2`. Matching weights
are natural numbers, so a heavier matching would exceed `w(M)` by at least
`1 > ε * w(M')`; hence a `(1 - ε)`-approximation with `ε < 2 / (n * N)` is optimal.
If `n * N = 0`, the condition `ε < 2 / (n * N)` reads `ε < 0` under Lean's division
convention, so with the predicate's `0 < ε` no approximate matching satisfies it.

## References

- R. Duan and S. Pettie, "Linear-Time Approximation for Maximum Weight Matching",
  Journal of the ACM 61 (2014), §1 (p. 1:2) and §2 (p. 1:9)
- R. Duan, S. Pettie and H.-H. Su, "Scaling Algorithms for Weighted Matching in
  General Graphs", ACM Transactions on Algorithms 14 (2018),
  https://arxiv.org/abs/1411.1919
-/

namespace MathlibExt.Combinatorics.Matching

open scoped NNReal

@[expose] public section

/-- The total weight `∑_{e ∈ E(M)} w(e)` of a subgraph `M`, counting each undirected edge once;
`M` need not be a matching. For a matching this is Duan and Pettie's weight: "The weight of a
matching is the sum of its edge weights." (Duan and Pettie, Journal of the ACM 61 (2014), §1,
p. 1:2.) -/
noncomputable def matchingWeight {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ≥0) (M : G.Subgraph) : ℝ≥0 := by
  classical
  letI : Finite (Sym2 V) := Quot.finite _
  letI := Fintype.ofFinite M.edgeSet
  exact ∑ e : M.edgeSet, w ⟨e.val, M.edgeSet_subset e.property⟩

/-- A `(1 - ε)`-approximate maximum weight matching. Here `G` is a finite simple graph (its
vertex type is finite), `w` gives each edge of `G` a nonnegative real weight, and `w(M)` is
`matchingWeight w M`, the sum of `w(e)` over the edges `e` of `M`, each undirected edge counted
once. `M` is a `(1 - ε)`-approximate maximum weight matching if `M` is a matching of `G`,
`0 < ε < 1`, and `(1 - ε) w(M') ≤ w(M)` for every matching `M'` of `G`.

The cardinality version is `IsApproximateMaximumMatching`, and
`integer_weight_approximation_is_optimal` states when such a matching is optimal for bounded
integer weights.

Source: R. Duan and S. Pettie, "Linear-Time Approximation for Maximum Weight Matching", Journal
of the ACM 61 (2014), §1, p. 1:2, for δ-approximate matchings, whose weight is at least δ times
the optimum, with δ ∈ [0, 1]; writing δ = 1 - ε with 0 < ε < 1 is this definition's convention.
-/
def IsApproximateMaximumWeightMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ≥0) (ε : ℝ) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ 0 < ε ∧ ε < 1 ∧
    ∀ M' : G.Subgraph, M'.IsMatching →
      (1 - ε) * (matchingWeight w M' : ℝ) ≤ (matchingWeight w M : ℝ)

end

open scoped Classical in
private theorem verts_ncard_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have : Fintype M.verts := Fintype.ofFinite M.verts
  have : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  let f := hM.toEdge
  have hmaps : ((Finset.univ : Finset M.verts) : Set M.verts).MapsTo f
      (Finset.univ : Finset M.edgeSet) := fun _ _ => Finset.mem_univ _
  have hcard := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := Finset.univ) (t := Finset.univ) hmaps
  rw [Finset.card_univ] at hcard
  have hfiber : ∀ b : M.edgeSet,
      (Finset.filter (fun a : M.verts => f a = b) Finset.univ).card = 2 := by
    intro b
    have hgen : ∀ (e : Sym2 V) (he : e ∈ M.edgeSet),
        (Finset.filter (fun a : M.verts => f a = ⟨e, he⟩) Finset.univ).card = 2 := by
      intro e
      refine Sym2.ind (fun u v => ?_) e
      intro he
      have huv : M.Adj u v := SimpleGraph.Subgraph.mem_edgeSet.mp he
      have hb : (⟨s(u, v), he⟩ : M.edgeSet) = ⟨s(u, v), huv⟩ := Subtype.ext rfl
      have hpre := hM.toEdge_preimage_singleton huv
      have hne : (⟨u, huv.fst_mem⟩ : M.verts) ≠ ⟨v, huv.snd_mem⟩ := by
        intro hcon
        have huv_ne := huv.ne
        apply huv_ne
        exact congrArg Subtype.val hcon
      have hfilter : (Finset.filter (fun a : M.verts => f a = ⟨s(u, v), he⟩)
          Finset.univ) = {⟨u, huv.fst_mem⟩, ⟨v, huv.snd_mem⟩} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ha
          have hamem : a ∈ f ⁻¹' ({⟨s(u, v), huv⟩} : Set M.edgeSet) := by
            simp [f, hb ▸ ha]
          rw [hpre] at hamem
          simpa using hamem
        · intro ha
          have hamem : a ∈ ({⟨u, huv.fst_mem⟩, ⟨v, huv.snd_mem⟩} : Set M.verts) := by
            simpa using ha
          rw [← hpre] at hamem
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hamem
          rw [hb]
          exact hamem
      rw [hfilter, Finset.card_pair hne]
    cases b with
    | mk e he => exact hgen e he
  simp only [hfiber] at hcard
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hcard
  have hverts : Fintype.card M.verts = M.verts.ncard :=
    Set.fintypeCard_eq_ncard M.verts
  have hedge : Fintype.card M.edgeSet = M.edgeSet.ncard :=
    Set.fintypeCard_eq_ncard M.edgeSet
  rw [hverts, hedge] at hcard
  omega

open scoped Classical in
private theorem two_mul_ncard_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard ≤ Nat.card V := by
  have heq := verts_ncard_eq hM
  have hle := Set.ncard_le_card M.verts
  omega

open scoped Classical in
private theorem weight_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (w : G.edgeSet → ℕ) (N : ℕ)
    (hw : ∀ e, w e ≤ N) (hM : M.IsMatching) :
    (matchingWeight (fun e => (w e : ℝ≥0)) M : ℝ) ≤
      (Nat.card V : ℝ) * (N : ℝ) / 2 := by
  classical
  let hF : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  have hcard : 2 * M.edgeSet.ncard ≤ Nat.card V := two_mul_ncard_le hM
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold matchingWeight
  simp only [NNReal.coe_sum]
  push_cast
  have hle : ∀ e ∈ (Finset.univ : Finset M.edgeSet),
      (w (⟨e.val, M.edgeSet_subset e.property⟩ : G.edgeSet) : ℝ) ≤ (N : ℝ) := by
    intro e _
    exact Nat.cast_le.mpr (hw _)
  have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset M.edgeSet)
    (fun e : M.edgeSet => (w (⟨e.val, M.edgeSet_subset e.property⟩ : G.edgeSet) : ℝ))
    (N : ℝ) hle
  rw [Finset.card_univ, Set.fintypeCard_eq_ncard M.edgeSet] at hsum
  rw [nsmul_eq_mul] at hsum
  have hcardR : (2 : ℝ) * (M.edgeSet.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
    have h : ((2 * M.edgeSet.ncard : ℕ) : ℝ) ≤ ((Nat.card V : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    push_cast at h
    linarith
  have hmul : ((2 : ℝ) * (M.edgeSet.ncard : ℝ)) * (N : ℝ) ≤
      (Nat.card V : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hcardR hNnonneg
  have hmul2 : 2 * ((M.edgeSet.ncard : ℝ) * (N : ℝ)) ≤
      (Nat.card V : ℝ) * (N : ℝ) := by
    calc 2 * ((M.edgeSet.ncard : ℝ) * (N : ℝ))
        = ((2 : ℝ) * (M.edgeSet.ncard : ℝ)) * (N : ℝ) := by ring
      _ ≤ (Nat.card V : ℝ) * (N : ℝ) := hmul
  have hdiv : (M.edgeSet.ncard : ℝ) * (N : ℝ) ≤
      (Nat.card V : ℝ) * (N : ℝ) / 2 := by
    linarith
  exact le_trans hsum hdiv

open scoped Classical in
private theorem weight_exists_nat {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℕ) (M : G.Subgraph) :
    ∃ n : ℕ, (matchingWeight (fun e => (w e : ℝ≥0)) M : ℝ) = (n : ℝ) := by
  classical
  let hF : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  refine ⟨∑ e : M.edgeSet, w ⟨e.val, M.edgeSet_subset e.property⟩, ?_⟩
  unfold matchingWeight
  simp only [NNReal.coe_sum]
  push_cast
  rfl

open scoped Classical in
private theorem approx_optimal {V : Type*} [Finite V] (G : SimpleGraph V)
    (w : G.edgeSet → ℕ) (N : ℕ) (hw : ∀ e, w e ≤ N) (ε : ℝ) (M : G.Subgraph)
    (happrox : IsApproximateMaximumWeightMatching (fun e => (w e : ℝ≥0)) ε M)
    (hε : ε < 2 / ((Nat.card V : ℝ) * (N : ℝ)))
    (M' : G.Subgraph) (hM' : M'.IsMatching) :
    matchingWeight (fun e => (w e : ℝ≥0)) M' ≤
      matchingWeight (fun e => (w e : ℝ≥0)) M := by
  classical
  obtain ⟨_, hε0, _, happroxH⟩ :=
    happrox
  have hb_le : (matchingWeight (fun e => (w e : ℝ≥0)) M' : ℝ) ≤
      (Nat.card V : ℝ) * (N : ℝ) / 2 :=
    weight_le w N hw hM'
  obtain ⟨m, hm⟩ := weight_exists_nat (w := w) (M := M)
  obtain ⟨n, hn⟩ := weight_exists_nat (w := w) (M := M')
  have hε0' : (0 : ℝ) ≤ ε := le_of_lt hε0
  have hXnonneg : (0 : ℝ) ≤ (Nat.card V : ℝ) * (N : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases hX0 : (Nat.card V : ℝ) * (N : ℝ) = 0
  · have h2div : (2 : ℝ) / ((Nat.card V : ℝ) * (N : ℝ)) = 0 := by
      rw [hX0, div_zero]
    rw [h2div] at hε
    linarith
  · have hXpos : (0 : ℝ) < (Nat.card V : ℝ) * (N : ℝ) :=
      lt_of_le_of_ne hXnonneg (Ne.symm hX0)
    have hNN : (matchingWeight (fun e => (w e : ℝ≥0)) M' : ℝ) ≤
        (matchingWeight (fun e => (w e : ℝ≥0)) M : ℝ) := by
      by_contra hcon
      have hlt : (matchingWeight (fun e => (w e : ℝ≥0)) M : ℝ) <
          (matchingWeight (fun e => (w e : ℝ≥0)) M' : ℝ) :=
        lt_of_not_ge hcon
      rw [hm, hn] at hlt
      have hmn : m < n := Nat.cast_lt.mp hlt
      have hsucc : m + 1 ≤ n := Nat.succ_le_of_lt hmn
      have hgap : ((m : ℝ) + 1) ≤ (n : ℝ) := by
        have h : (((m + 1 : ℕ)) : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_le.mpr hsucc
        push_cast at h
        linarith
      have happroxMN := happroxH M' hM'
      rw [hm, hn] at happroxMN
      have hdiff : (n : ℝ) - (m : ℝ) ≤ ε * (n : ℝ) := by
        have h1 : (1 - ε) * (n : ℝ) ≤ (m : ℝ) := happroxMN
        have heq : (1 - ε) * (n : ℝ) = (n : ℝ) - ε * (n : ℝ) := by ring
        rw [heq] at h1
        linarith
      have hbR : (n : ℝ) ≤ (Nat.card V : ℝ) * (N : ℝ) / 2 := by
        rw [← hn]
        exact hb_le
      have hmul_le : ε * (n : ℝ) ≤ ε * ((Nat.card V : ℝ) * (N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hbR hε0'
      have hεX : ε * ((Nat.card V : ℝ) * (N : ℝ)) < 2 := by
        have h := (lt_div_iff₀ hXpos).mp hε
        linarith [h]
      have hsmall : ε * ((Nat.card V : ℝ) * (N : ℝ) / 2) < 1 := by
        have heq : ε * ((Nat.card V : ℝ) * (N : ℝ) / 2) =
            ε * ((Nat.card V : ℝ) * (N : ℝ)) / 2 := by ring
        rw [heq]
        linarith
      linarith [hdiff, hmul_le, hsmall, hgap]
    exact NNReal.coe_le_coe.mp hNN

/-- **Bounded integer weights and exactness of sufficiently accurate approximations.**
For a finite simple graph with `n` vertices and integer edge weights in `{0, …, N}`,
every matching has weight at most `n * N / 2`, hence so does the optimum.
A `(1 - ε)`-approximate maximum weight matching is optimal if `ε < 2 / (n * N)`.
The approximation predicate includes `0 < ε < 1`. If `n * N = 0`, all matching
weights are zero; the bound still applies, and the strict reciprocal condition
has no solutions under Lean's total division convention.

Source version: Duan and Pettie's rounding display uses `|M*| ≤ n/2` (§2), and their scaling
algorithm assumes weights `w : E → {1, 2, …, N}` (p. 1:9). This statement extends that setting to
zero weights and an arbitrary bound `N`.

Sources: R. Duan and S. Pettie, "Linear-Time Approximation for Maximum Weight
Matching", Journal of the ACM 61 (2014), §1 (p. 1:2) and §2 (p. 1:9);
R. Duan, S. Pettie and H.-H. Su,
"Scaling Algorithms for Weighted Matching in General Graphs", ACM Transactions
on Algorithms 14 (2018), https://arxiv.org/abs/1411.1919.
-/
public theorem integer_weight_approximation_is_optimal {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : G.edgeSet → ℕ) (N : ℕ) (hw : ∀ e, w e ≤ N) :
    (∀ M : G.Subgraph, M.IsMatching →
      (matchingWeight (fun e => (w e : ℝ≥0)) M : ℝ) ≤
        (Nat.card V : ℝ) * (N : ℝ) / 2) ∧
    (∀ (ε : ℝ) (M : G.Subgraph),
      IsApproximateMaximumWeightMatching (fun e => (w e : ℝ≥0)) ε M →
      ε < 2 / ((Nat.card V : ℝ) * (N : ℝ)) →
      ∀ M' : G.Subgraph, M'.IsMatching →
        matchingWeight (fun e => (w e : ℝ≥0)) M' ≤
          matchingWeight (fun e => (w e : ℝ≥0)) M) := by
  refine ⟨?_, ?_⟩
  · intro M hM
    exact weight_le w N hw hM
  · intro ε M happrox hε M' hM'
    exact approx_optimal G w N hw ε M happrox hε M' hM'

end MathlibExt.Combinatorics.Matching
