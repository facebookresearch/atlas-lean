/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral expansion and cut rank

Apply the mixing inequality to the cut side and the complement of its neighbourhood. A basis
chosen from the cut matrix rows covers all nonzero columns, with at most the degree many
columns per basis row. The smaller side of the cut gives the balanced-cut estimate.
-/

public section

namespace MathlibExt.Combinatorics.SpectralExpander

open SimpleGraph Finset Matrix Submodule

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev nbr (S : Finset V) := S.biUnion (fun x ↦ G.neighborFinset x)
private abbrev block (K : Type*) [Field K] (S : Finset V) :=
  (G.adjMatrix K).submatrix (fun x : S ↦ x.val) (fun y : (Sᶜ : Finset V) ↦ y.val)

private theorem tanner {d : ℕ} {μ : ℝ} (h : IsSpectralExpander G d μ) (hd : 0 < d)
    (S : Finset V) : (S.card : ℝ) * Fintype.card V ≤
      (nbr G S).card * (S.card + μ ^ 2 * (Fintype.card V - S.card : ℝ)) := by
  classical
  let T := (nbr G S)ᶜ
  have hz : G.interedges S T = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨hs, ht, ha⟩ := G.mem_interedges_iff.mp he
    exact (mem_compl.mp ht) (mem_biUnion.mpr ⟨_, hs, (G.mem_neighborFinset _ _).mpr ha⟩)
  let n := (Fintype.card V : ℝ)
  let a := (S.card : ℝ) / n
  let b := (T.card : ℝ) / n
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs : (S.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_univ S
  have ht : (T.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast card_le_univ T
  obtain hn0 | hnpos := hn.eq_or_lt
  · have hS : (S.card : ℝ) = 0 := le_antisymm (hn0 ▸ hs) (Nat.cast_nonneg _)
    change _ * n ≤ _ * (_ + μ ^ 2 * (n - _))
    simp [hS, ← hn0]
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hn
  have hb : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hn
  have ha1 : a ≤ 1 := (div_le_one hnpos).mpr hs
  have hb1 : b ≤ 1 := (div_le_one hnpos).mpr ht
  have H := expander_mixing_lemma h hd S T
  rw [hz, card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg ha hb)] at H
  change a * b ≤ μ * √(a * (1-a) * (b * (1-b))) at H
  have hsq := pow_le_pow_left₀ (mul_nonneg ha hb) H 2
  rw [mul_pow μ, Real.sq_sqrt (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha1))
    (mul_nonneg hb (sub_nonneg.mpr hb1)))] at hsq
  have dens : a*b ≤ μ^2 * (1-a) * (1-b) := by
    rcases (mul_nonneg ha hb).eq_or_lt with he | he
    · rw [← he]; positivity
    exact (mul_le_mul_iff_right₀ he).mp (by nlinarith only [hsq])
  have hc : (T.card : ℝ) + (nbr G S).card = n := by
    dsimp only [T, n]; exact_mod_cast card_compl_add_card (nbr G S)
  dsimp only [a,b] at dens
  field_simp [hnpos.ne'] at dens
  change _ * n ≤ _ * (_ + μ^2 * (n - _))
  rw [show ((nbr G S).card : ℝ) = n - T.card by linarith only [hc]]
  nlinarith only [dens]

private theorem cover_by_rows (K : Type*) [Field K] {d : ℕ} (hr : G.IsRegularOfDegree d)
    (S : Finset V) : (nbr G S).card ≤ S.card + d * (block G K S).rank := by
  classical
  let A := block G K S
  obtain ⟨B, hB, hcard, hspan, _⟩ := exists_finset_span_eq_linearIndepOn K (Set.range A.row)
  have rep (b : ↥B) : ∃ i, A.row i = b.val := hB b.prop
  choose i hi using rep
  let U := (univ : Finset ↥B).biUnion (fun b ↦ G.neighborFinset (i b).val)
  have hcover : nbr G S ⊆ S ∪ U := by
    intro y hy
    by_cases hys : y ∈ S
    · exact mem_union_left _ hys
    apply mem_union_right
    by_contra hmiss
    let j : ↥(Sᶜ : Finset V) := ⟨y, mem_compl.mpr hys⟩
    let ev : (↥(Sᶜ : Finset V) → K) →ₗ[K] K := LinearMap.proj j
    have zeros : span K (Set.range A.row) ≤ ev.ker := by
      rw [← hspan, span_le]
      intro b hb
      let z : ↥B := ⟨b,hb⟩
      have hna : ¬G.Adj (i z).val y := fun hadj ↦
        hmiss (mem_biUnion.mpr ⟨z, mem_univ _, (G.mem_neighborFinset _ _).mpr hadj⟩)
      change b j = 0
      rw [← show A.row (i z) = b from hi z]
      change G.adjMatrix K _ y = 0
      simp [adjMatrix_apply, hna]
    obtain ⟨x, hx, hyx⟩ := mem_biUnion.mp hy
    let a : ↥S := ⟨x,hx⟩
    have h0 := zeros (subset_span (Set.mem_range_self a))
    change G.adjMatrix K x y = 0 at h0
    simp [adjMatrix_apply, (G.mem_neighborFinset _ _).mp hyx] at h0
  have hcount : U.card ≤ B.card * d := calc
    _ ≤ ∑ b : ↥B, (G.neighborFinset (i b).val).card := card_biUnion_le
    _ = _ := by simp [hr _]
  rw [← A.rank_eq_finrank_span_row] at hcard
  exact (card_le_card hcover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (hcount.trans_eq (by rw [hcard, Nat.mul_comm])) _))

private theorem rank_flip (K : Type*) [Field K] (S : Finset V) :
    (block G K Sᶜ).rank = (block G K S).rank := by
  let e : ↥(Sᶜᶜ : Finset V) ≃ ↥S := Equiv.subtypeEquivRight (fun v ↦ by simp)
  have eqn : block G K Sᶜ = (block G K S)ᵀ.submatrix (Equiv.refl _) e := by
    ext x y
    change G.adjMatrix K x.val y.val = G.adjMatrix K (e y).val x.val
    simp [e, adjMatrix_apply, G.adj_comm]
  rw [eqn, rank_submatrix, rank_transpose]

private theorem rank_bound (K : Type*) [Field K] {d : ℕ} {μ : ℝ}
    (h : IsSpectralExpander G d μ) (hd : 0 < d) (S : Finset V) :
    (1-μ^2) * S.card * (Fintype.card V - S.card : ℝ) ≤
      d * ((block G K S).rank : ℝ) * (S.card + μ^2 * (Fintype.card V - S.card : ℝ)) := by
  have hsize : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have hc : ((nbr G S).card : ℝ) ≤ S.card + d * ((block G K S).rank : ℝ) := by
    exact_mod_cast cover_by_rows G K h.1 S
  have hn := tanner G h hd S
  have hp : 0 ≤ (S.card : ℝ) + μ^2 * (Fintype.card V - S.card : ℝ) := by positivity
  nlinarith only [hn.trans (mul_le_mul_of_nonneg_right hc hp)]

private theorem small_side {s n r μ : ℝ} (hs : n / 3 ≤ s) (hs' : s ≤ n / 2) (hn : 0 < n)
    (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hμ' : μ ≤ 7 / 10)
    (h : (1 - μ ^ 2) * s * (n - s) ≤ 7 * r * (s + μ ^ 2 * (n - s))) : n / 41 ≤ r := by
  have hnS : 0 ≤ n - s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hm : μ ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hμ hμ' 2
  have h₁ := mul_le_mul_of_nonneg_right hm (mul_nonneg hs0 hnS)
  have h₂ := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hr) hnS)
  have h' : 51 * s * (n - s) ≤ 7 * r * (100 * s + 49 * (n - s)) := by
    nlinarith only [h, h₁, h₂]
  have hp : 0 < 100 * s + 49 * (n - s) := by linarith
  by_contra! low
  have h₃ := mul_lt_mul_of_pos_right low hp
  -- A nonnegative quadratic on the interval from n/3 to n/2.
  have h₄ := mul_nonneg (show 0 ≤ 3 * s - n by linarith) (show 0 ≤ n - 2 * s by linarith)
  have h₅ := mul_nonneg (show 0 ≤ n - 2 * s by linarith) hn.le
  nlinarith only [h', h₃, h₄, h₅, sq_pos_of_pos hn]

/-- **Cut-rank bounds for spectral expanders of positive degree.**
Let $G$ be a simple $d$-regular graph on $n$ vertices with $d>0$. Suppose that on mean-zero
real functions the normalized adjacency operator has Euclidean operator norm at most $\mu\ge0$.
For a set $S$ of size $s$, let $N(S)$ consist of all vertices adjacent to some vertex of $S$,
whether or not they lie in $S$. Then $|N(S)|\ge sn/(s+\mu^2(n-s))$, with a zero quotient when the
denominator is zero. Over any field, the rank $r$ of the adjacency submatrix with rows in $S$
and columns outside $S$ satisfies $(1-\mu^2)s(n-s)\le dr(s+\mu^2(n-s))$.
If $d=7$, $\mu\le 7/10$ and $n/3\le s\le 2n/3$, then $r\ge n/41$.

Source: D. A. Spielman, *Properties of Expanders*,
[§10.3, Theorem 10.3.1, p. 10-4](https://www.cs.yale.edu/homes/spielman/561/2009/lect10-09.pdf#page=4),
states Tanner's neighbourhood bound for a regular graph that spectrally approximates the scaled
complete graph. The case of a zero denominator and the two cut-rank bounds over arbitrary fields
are not stated there and are proved here. -/
theorem spectral_expansion_cut_rank (K : Type*) [Field K] {d : ℕ} {μ : ℝ}
    (h : IsSpectralExpander G d μ) (hd : 0 < d) (S : Finset V) :
    let n := (Fintype.card V : ℝ)
    let s := (S.card : ℝ)
    let r : ℝ := ((G.adjMatrix K).submatrix (fun x : S ↦ x.val)
      (fun y : (Sᶜ : Finset V) ↦ y.val)).rank
    s * n / (s + μ ^ 2 * (n - s)) ≤ (S.biUnion (fun x ↦ G.neighborFinset x)).card ∧
    (1 - μ ^ 2) * s * (n - s) ≤ d * r * (s + μ ^ 2 * (n - s)) ∧
    (d = 7 → μ ≤ 7 / 10 → n / 3 ≤ s → s ≤ 2 * n / 3 → n / 41 ≤ r) := by
  intro n s r
  have hs : s ≤ n := by dsimp [s, n]; exact_mod_cast card_le_univ S
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hden : 0 ≤ s + μ ^ 2 * (n - s) :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs))
  refine ⟨?_, rank_bound G K h hd S, ?_⟩
  · rcases hden.eq_or_lt with h0 | hp
    · simp [← h0]
    exact (div_le_iff₀ hp).mpr (tanner G h hd S)
  · rintro rfl hμ hlo hhi
    rcases hn.eq_or_lt with h0 | hp
    · rw [← h0, zero_div]; exact Nat.cast_nonneg _
    have hc : (Sᶜ.card : ℝ) + s = n := by dsimp [s, n]; exact_mod_cast card_compl_add_card S
    by_cases small : s ≤ n / 2
    · exact small_side hlo small hp (Nat.cast_nonneg _) h.2.1 hμ (rank_bound G K h hd S)
    change n / 41 ≤ ((block G K S).rank : ℝ)
    rw [← rank_flip G K S]
    exact small_side (s := (Sᶜ.card : ℝ)) (by linarith) (by linarith) hp (Nat.cast_nonneg _)
      h.2.1 hμ (rank_bound G K h hd Sᶜ)

end MathlibExt.Combinatorics.SpectralExpander
