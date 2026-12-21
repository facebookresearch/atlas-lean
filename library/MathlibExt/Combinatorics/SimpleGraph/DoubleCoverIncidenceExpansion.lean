/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

/-!
# Vertex expansion in the incidence graph of a bipartite double cover

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.3, Theorem 11.2.15, pp. 209–211. The book proves expansion of
the edge–vertex incidence graph of the double cover using an unnormalized spectral parameter.
Here its neighborhood is represented by tagged endpoints, and the spectral hypothesis is on
normalized adjacency.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SpectralExpander

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Tagged endpoint neighborhood.** Given a type $V$ with decidable equality and a finite set
$S\subseteq V\times V$, take the first endpoints of its pairs in a left copy of $V$ and the
second endpoints in a separate right copy. Thus each oriented edge contributes its source on
the left and its target on the right.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2, Definitions 11.2.13–14 and Theorem 11.2.15, pp. 209–211
(endpoints). -/
def coverEndpoints (S : Finset (V × V)) : Finset (V ⊕ V) :=
  (S.image Prod.fst).disjSum (S.image Prod.snd)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem outgoing (v : V) :
    (G.interedges univ univ).filter (fun e ↦ e.1 = v) = (G.neighborFinset v).image (Prod.mk v) := by
  ext ⟨a,b⟩
  simp [SimpleGraph.mem_interedges_iff, Prod.mk.injEq, and_comm]
  grind

private theorem incoming (v : V) :
    (G.interedges univ univ).filter (fun e ↦ e.2 = v) =
      (G.neighborFinset v).image (fun a ↦ (a, v)) := by
  ext ⟨a,b⟩
  simp [SimpleGraph.mem_interedges_iff, Prod.mk.injEq]
  grind [SimpleGraph.adj_comm]

/-- **Sizes and degrees of the incidence graph.** For a finite $d$-regular simple graph on $N$
vertices, the double cover has $Nd$ ordered edges and $2N$ tagged vertices. In their incidence
graph every edge sees two endpoints and every tagged vertex is incident to $d$ edges.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2, Theorem 11.2.15, pp. 209–211 (incidence parameters). -/
theorem coverIncidence_parameters {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    let E := G.interedges univ univ
    E.card = Fintype.card V * d ∧ Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
    (∀ e ∈ E, (coverEndpoints {e}).card = 2) ∧
    ∀ z : V ⊕ V, (E.filter fun e ↦ z ∈ coverEndpoints {e}).card = d := by
  dsimp only
  have ho (v : V) : ((G.interedges univ univ).filter (fun e ↦ e.1 = v)).card = d := by
    rw [outgoing, card_image_of_injective _ (Prod.mk_right_injective v),
      G.card_neighborFinset_eq_degree, hreg]
  refine ⟨?_, by simp [two_mul], fun e _ ↦ by simp [coverEndpoints], ?_⟩
  · rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
    simp [ho]
  · rintro (v | v)
    · simpa [coverEndpoints, eq_comm] using ho v
    · have hin : ((G.interedges univ univ).filter (fun e ↦ e.2 = v)).card = d := by
        rw [incoming, card_image_of_injective _ (Prod.mk_left_injective v),
          G.card_neighborFinset_eq_degree, hreg]
      simpa [coverEndpoints, eq_comm] using hin

private theorem expand_numeric {m a b N d c β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : 0 < N) (hd : 0 < d) (hβ : 0 < β)
    (hm : m ≤ d * a * b / N + c * Real.sqrt (a * b)) (hsmall : m ≤ β * (β - c) * N / d) :
    2 * m / β ≤ a + b := by
  let x := Real.sqrt (a*b)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x^2 = a*b := Real.sq_sqrt (mul_nonneg ha hb)
  have hmain : m ≤ β*x := by
    by_contra! hbad
    have hx' : d*x ≤ (β-c)*N := by
      apply le_of_mul_le_mul_left (a := β) _ hβ
      have h₁ := mul_le_mul_of_nonneg_right hbad.le hd.le
      have h₂ := (le_div_iff₀ hd).mp hsmall
      calc β*(d*x) = β*x*d := by ring
           _ ≤ m*d := h₁
           _ ≤ β*(β-c)*N := h₂
           _ = _ := by ring
    have hquad : d*a*b/N ≤ (β-c)*x := by
      apply (div_le_iff₀ hN).2
      calc d*a*b = (d*x)*x := by rw [mul_assoc, ← hxx]; ring
           _ ≤ ((β-c)*N)*x := mul_le_mul_of_nonneg_right hx' hx
           _ = _ := by ring
    change m ≤ d*a*b/N + c*x at hm
    nlinarith
  have ham : x ≤ (a+b)/2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (a-b)]⟩
  apply (div_le_iff₀ hβ).2
  nlinarith [mul_le_mul_of_nonneg_left ham hβ.le]

/-- **Spectral expansion of tagged endpoints.** Let $G$ be a $d$-regular simple graph on $N>0$
vertices. Suppose the normalized adjacency operator has norm at most $\lambda$ on vectors of
coordinate sum zero, and put $c=d\lambda$. Fix $0<\beta\le d$. For any set
$S$ of ordered adjacent pairs with $|S|\le\beta(\beta-c)N/d$, at least $2|S|/\beta$ endpoints
occur, counting first endpoints and second endpoints in separate copies of the vertex set.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.3, Theorem 11.2.15, pp. 209–211. The book's spectral
parameter is unnormalized (it plays the role of $c$ here) and the book takes $c\le\beta\le d$.
Here $c=d\lambda$ for normalized adjacency, and the size hypothesis is the absolute cutoff
$|S|\le\beta(\beta-c)N/d$; for $0<\beta<c$ it is vacuous. -/
theorem coverEndpoints_expansion [Nonempty V] {d : ℕ} {lam β : ℝ} (h : IsSpectralExpander G d lam)
    (hβ : 0 < β) (hβd : β ≤ d) (S : Finset (V × V))
    (hS : S ⊆ G.interedges univ univ)
    (hsmall : (S.card : ℝ) ≤ β * (β - d * lam) * Fintype.card V / d) :
    2 * S.card / β ≤ ((coverEndpoints S).card : ℝ) := by
  let A := S.image Prod.fst
  let B := S.image Prod.snd
  have sub : S ⊆ G.interedges A B := by
    intro e he
    exact G.mem_interedges_iff.mpr ⟨mem_image_of_mem _ he, mem_image_of_mem _ he,
      (G.mem_interedges_iff.mp (hS he)).2.2⟩
  have hm := (abs_le.mp (abs_card_interedges_sub_le h A B)).2
  have hm' : (S.card : ℝ) ≤ (G.interedges A B).card := by exact_mod_cast card_le_card sub
  rw [coverEndpoints, card_disjSum, Nat.cast_add]
  exact expand_numeric (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos)
    (hβ.trans_le hβd) hβ (by
      change _ ≤ d * (A.card : ℝ) * B.card / Fintype.card V + _; linarith) hsmall

end MathlibExt.Combinatorics.SpectralExpander
