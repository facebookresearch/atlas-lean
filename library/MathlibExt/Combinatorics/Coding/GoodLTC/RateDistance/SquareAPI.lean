/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MathlibExt.Combinatorics.Coding.GoodLTC.Basic
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Squares of the left-right Cayley complex: re-rooting, counting and expansion

Basic facts about the squares of the left-right Cayley complex of a labelled symmetric generating
family `S` of size `r` of a finite group `G` (see `MathlibExt.Combinatorics.Coding.GoodLTC.Basic`).

A square is a class of rooted squares `(g, i, j)` under re-rooting at the left neighbor
`gen i * g` (with label `invLabel i`) and at the right neighbor `g * gen j` (with label
`invLabel j`). Since `invLabel` has no fixed point, the four rooted representatives `(g, i, j)`,
`(gen i * g, invLabel i, j)`, `(g * gen j, i, invLabel j)` and
`(gen i * g * gen j, invLabel i, invLabel j)` carry four different label pairs, so every square has
exactly four rooted representatives and `|G| r² = 4 · #squares`. No no-conjugacy condition is
assumed, so the four corners of a square need not be distinct, and the same square may occur several
times in the local view of a vertex.

The Cayley graph of `S` enters through its adjacency matrix `S.cayleyMatrix`, with entries
`#{i | gen i * g = h}`: it is symmetric with row sums `r`, and `S.IsExpander λ` says exactly that
it is a spectral bound with constant `λ r` in the sense of
`MathlibExt.Combinatorics.SpectralExpander.IsSpectralBound`. The expander mixing lemma of that file
then gives the one-set bound used for the distance of the square code.

## Main results

* `SymmGen.mkSquare_gen_mul_inv`, `SymmGen.mkSquare_mul_gen_inv`: re-rooting does not change the
  square; `SymmGen.localView_gen_mul_inv`, `SymmGen.localView_mul_gen_inv` are the same facts for
  local views.
* `SymmGen.card_filter_mkSquare`: for every property `p` of squares, the number of rooted squares
  whose square satisfies `p` is `4` times the number of squares satisfying `p`.
* `SymmGen.card_mul_sq_eq_four_mul_card_square`: `|G| r² = 4 · #squares`.
* `SymmGen.card_rooted_support_eq_sum`: the number of rooted squares on which `f` is nonzero is the
  sum over column labels `j` and vertices `g` of the weight of the column `j` of the local view of
  `f` at `g`; `SymmGen.card_rooted_support_eq`: it is `4` times the weight of `f`.
* `SymmGen.isExpander_iff_isSpectralBound`: `S.IsExpander λ` if and only if `S.cayleyMatrix` is a
  spectral bound with constant `λ r`.
* `SymmGen.IsExpander.sum_card_gen_mul_mem_le`: for a `λ`-expander with `λ ≥ 0` and `R ⊆ G`,
  $\sum_{g \in R} \#\{i : g_i g \in R\} \le r \lvert R\rvert^2 / \lvert G\rvert
  + \lambda r \lvert R\rvert$.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Definition 2.1, Remarks 2.2–2.3 and Lemma 2.10.
-/

namespace MathlibExt.Combinatorics.GoodLTC.SymmGen

open Finset Matrix

variable {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r)

theorem mkSquare_surjective (q : S.Square) : ∃ g i j, S.mkSquare g i j = q := by
  obtain ⟨⟨g, i, j⟩, rfl⟩ := Quotient.mk_surjective q
  exact ⟨g, i, j, rfl⟩

/-- **Re-rooting a square at its left neighbor.** For a group $G$ and a labelled symmetric
generating family $(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels,
$[g_i g, \iota(i), j] = [g, i, j]$ for every $g \in G$ and all labels $i, j$. -/
@[simp] theorem mkSquare_gen_mul_inv (g : G) (i j : Fin r) :
    S.mkSquare (S.gen i * g) (S.invLabel i) j = S.mkSquare g i j :=
  (Quotient.sound (Or.inr (Or.inl rfl) : S.squareSetoid.r (g, i, j) (S.flipL (g, i, j)))).symm

/-- **Re-rooting a square at its right neighbor.** For a group $G$ and a labelled symmetric
generating family $(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels,
$[g g_j, i, \iota(j)] = [g, i, j]$ for every $g \in G$ and all labels $i, j$. -/
@[simp] theorem mkSquare_mul_gen_inv (g : G) (i j : Fin r) :
    S.mkSquare (g * S.gen j) i (S.invLabel j) = S.mkSquare g i j :=
  (Quotient.sound (Or.inr (Or.inr (Or.inl rfl)) :
    S.squareSetoid.r (g, i, j) (S.flipR (g, i, j)))).symm

/-- **Local views across a left edge.** For a group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels and a function $f$ on the squares of
the left-right Cayley complex, the entry $(\iota(i), j)$ of the local view of $f$ at $g_i g$ equals
the entry $(i, j)$ of the local view of $f$ at $g$, for every $g \in G$ and all labels $i, j$. -/
@[simp] theorem localView_gen_mul_inv {α : Type*} (f : S.Square → α) (g : G) (i j : Fin r) :
    S.localView f (S.gen i * g) (S.invLabel i) j = S.localView f g i j := by
  simp [localView]

/-- **Local views across a right edge.** For a group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels and a function $f$ on the squares of
the left-right Cayley complex, the entry $(i, \iota(j))$ of the local view of $f$ at $g g_j$ equals
the entry $(i, j)$ of the local view of $f$ at $g$, for every $g \in G$ and all labels $i, j$. -/
@[simp] theorem localView_mul_gen_inv {α : Type*} (f : S.Square → α) (g : G) (i j : Fin r) :
    S.localView f (g * S.gen j) i (S.invLabel j) = S.localView f g i j := by
  simp [localView]

/-- **Rooted representatives of a square.** For a group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels, $g \in G$ and labels $i, j$, a triple
$(h, k, l) \in G \times \{0, \dots, r - 1\}^2$ satisfies $[h, k, l] = [g, i, j]$ if and only if it
is one of $(g, i, j)$, $(g_i g, \iota(i), j)$, $(g g_j, i, \iota(j))$ and
$(g_i g g_j, \iota(i), \iota(j))$. -/
theorem mkSquare_eq_mkSquare_iff [DecidableEq G] {g : G} {i j : Fin r} {s : G × Fin r × Fin r} :
    S.mkSquare s.1 s.2.1 s.2.2 = S.mkSquare g i j ↔
      s ∈ ({(g, i, j), S.flipL (g, i, j), S.flipR (g, i, j), S.flipL (S.flipR (g, i, j))} :
        Finset (G × Fin r × Fin r)) := by
  constructor
  · intro h
    have : s = (g, i, j) ∨ s = S.flipL (g, i, j) ∨ s = S.flipR (g, i, j) ∨
        s = S.flipL (S.flipR (g, i, j)) := Quotient.exact h.symm
    simpa using this
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [flipL, flipR]

variable [Fintype G]

/-- **Every square has exactly four rooted representatives.** For a finite group $G$, a labelled
symmetric generating family $(g_i)_{i < r}$ of $G$, $g \in G$ and labels $i, j$, exactly four
triples $(h, k, l) \in G \times \{0, \dots, r - 1\}^2$ satisfy $[h, k, l] = [g, i, j]$. -/
theorem card_filter_mkSquare_eq [DecidableEq S.Square] (g : G) (i j : Fin r) :
    #{s : G × Fin r × Fin r | S.mkSquare s.1 s.2.1 s.2.2 = S.mkSquare g i j} = 4 := by
  classical
  have hset : (univ.filter fun s : G × Fin r × Fin r =>
      S.mkSquare s.1 s.2.1 s.2.2 = S.mkSquare g i j) =
      {(g, i, j), S.flipL (g, i, j), S.flipR (g, i, j), S.flipL (S.flipR (g, i, j))} := by
    ext s
    simp only [mem_filter, mem_univ, true_and]
    exact S.mkSquare_eq_mkSquare_iff
  rw [hset]
  have hi := S.invLabel_ne i
  have hj := S.invLabel_ne j
  simp [flipL, flipR, hi, Ne.symm hi, Ne.symm hj]

/-- **Counting rooted squares.** For a finite group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ and a property $P$ of the squares of the left-right Cayley complex, the
number of triples $(g, i, j) \in G \times \{0, \dots, r - 1\}^2$ such that $[g, i, j]$ has $P$ is
four times the number of squares that have $P$. -/
theorem card_filter_mkSquare (p : S.Square → Prop) [DecidablePred p] :
    #{s : G × Fin r × Fin r | p (S.mkSquare s.1 s.2.1 s.2.2)} = 4 * #{q | p q} := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun s : G × Fin r × Fin r => S.mkSquare s.1 s.2.1 s.2.2)
    (t := univ.filter p) fun s hs => by simpa using hs, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨g, i, j, rfl⟩ := S.mkSquare_surjective q
  rw [← S.card_filter_mkSquare_eq g i j, filter_filter]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [h]
  simpa using hq

/-- **Number of squares of the left-right Cayley complex.** For a finite group $G$ and a labelled
symmetric generating family $(g_i)_{i < r}$ of $G$, $|G|\, r^2 = 4N$, where $N$ is the number of
squares of the left-right Cayley complex. -/
theorem card_mul_sq_eq_four_mul_card_square :
    Fintype.card G * r ^ 2 = 4 * Fintype.card S.Square := by
  classical
  simpa [Fintype.card_prod, sq] using S.card_filter_mkSquare fun _ => True

/-- **Rooted support as a sum of column weights.** Let $G$ be a finite group, $(g_i)_{i < r}$ a
labelled symmetric generating family of $G$ and $f$ a function from the squares of the left-right
Cayley complex to a set $M$ with a distinguished element $0$. Then the number of triples
$(g, i, j) \in G \times \{0, \dots, r - 1\}^2$ with $f([g, i, j]) \ne 0$ equals
$\sum_{j < r} \sum_{g \in G} \operatorname{wt}\bigl(i \mapsto f([g, i, j])\bigr)$, where the
Hamming weight $\operatorname{wt}$ of a word is its number of entries different from $0$. -/
theorem card_rooted_support_eq_sum {M : Type*} [Zero M] [DecidableEq M] (f : S.Square → M) :
    (#{s : G × Fin r × Fin r | f (S.mkSquare s.1 s.2.1 s.2.2) ≠ 0} : ℝ) =
      ∑ j, ∑ g, (hammingNorm fun i => S.localView f g i j : ℝ) := by
  classical
  simp only [hammingNorm, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp only [localView]
  conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rfl

/-- **Rooted support and Hamming weight.** Let $G$ be a finite group, $(g_i)_{i < r}$ a labelled
symmetric generating family of $G$ and $f$ a function from the squares of the left-right Cayley
complex to a set $M$ with a distinguished element $0$. Then the number of triples
$(g, i, j) \in G \times \{0, \dots, r - 1\}^2$ with $f([g, i, j]) \ne 0$ is four times the number
of squares $q$ with $f(q) \ne 0$. -/
theorem card_rooted_support_eq {M : Type*} [Zero M] [DecidableEq M] (f : S.Square → M) :
    #{s : G × Fin r × Fin r | f (S.mkSquare s.1 s.2.1 s.2.2) ≠ 0} = 4 * hammingNorm f :=
  S.card_filter_mkSquare fun q => f q ≠ 0

section Cayley

open SpectralExpander

variable [DecidableEq G]

/-- **Adjacency matrix of the Cayley graph.** For a group $G$ and a labelled symmetric generating
family $(g_i)_{i < r}$ of $G$, the real matrix $M$ indexed by $G \times G$ whose entry $M_{g, h}$
is the number of labels $i$ with $g_i g = h$. -/
noncomputable def cayleyMatrix : Matrix G G ℝ :=
  fun g h => #{i | S.gen i * g = h}

/-- **Action of the Cayley adjacency matrix.** For a finite group $G$ and a labelled symmetric
generating family $(g_i)_{i < r}$ of $G$ with adjacency matrix $M$, where $M_{g, h}$ is the number
of labels $i$ with $g_i g = h$, $(M x)(g) = \sum_{i < r} x(g_i g)$ for every $x : G \to \mathbb{R}$
and every $g \in G$. -/
theorem cayleyMatrix_mulVec (x : G → ℝ) (g : G) :
    (S.cayleyMatrix *ᵥ x) g = ∑ i, x (S.gen i * g) := by
  simp only [mulVec, dotProduct, cayleyMatrix, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [Fintype G] in
/-- **Symmetry of the Cayley adjacency matrix.** For a group $G$ and a labelled symmetric generating
family $(g_i)_{i < r}$ of $G$, the adjacency matrix $M$, where $M_{g, h}$ is the number of labels
$i$ with $g_i g = h$, satisfies $M^{\mathsf{T}} = M$. -/
theorem cayleyMatrix_transpose : S.cayleyMatrixᵀ = S.cayleyMatrix := by
  ext g h
  simp only [transpose_apply, cayleyMatrix]
  congr 1
  refine card_nbij' S.invLabel S.invLabel ?_ ?_ ?_ ?_ <;> intro i hi <;>
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
  · rw [S.gen_invLabel, ← hi]; group
  · rw [S.gen_invLabel, ← hi]; group
  · exact S.invLabel_invLabel i
  · exact S.invLabel_invLabel i

/-- **Row sums of the Cayley adjacency matrix.** For a finite group $G$ and a labelled symmetric
generating family $(g_i)_{i < r}$ of $G$, every row of the adjacency matrix $M$, where $M_{g, h}$
is the number of labels $i$ with $g_i g = h$, sums to $r$. -/
theorem cayleyMatrix_mulVec_one : S.cayleyMatrix *ᵥ (1 : G → ℝ) = (r : ℝ) • (1 : G → ℝ) := by
  ext g
  simp [cayleyMatrix_mulVec]

/-- **Expansion as a spectral bound on the adjacency matrix.** Let $G$ be a finite group,
$(g_i)_{i < r}$ a labelled symmetric generating family of $G$, $M$ its adjacency matrix, where
$M_{g, h}$ is the number of labels $i$ with $g_i g = h$, and $\lambda \in \mathbb{R}$. The family
is a $\lambda$-expander if and only if $\lVert M x \rVert^2 \le (\lambda r)^2 \lVert x \rVert^2$
(Euclidean norms) for every $x : G \to \mathbb{R}$ with $\sum_{g \in G} x(g) = 0$. -/
theorem isExpander_iff_isSpectralBound (lam : ℝ) :
    S.IsExpander lam ↔ IsSpectralBound S.cayleyMatrix (lam * r) := by
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  simp only [dotProduct, cayleyMatrix_mulVec, sq]

variable {S}

/-- **Expander mixing lemma for one set.** Let $G$ be a finite group and $(g_i)_{i < r}$ a labelled
symmetric generating family of $G$ that is a $\lambda$-expander, with $\lambda \ge 0$. Then for
every $R \subseteq G$,
$\sum_{g \in R} \#\{i < r : g_i g \in R\} \le r \lvert R\rvert^2 / \lvert G\rvert
+ \lambda r \lvert R\rvert$. -/
theorem IsExpander.sum_card_gen_mul_mem_le {lam : ℝ} (hS : S.IsExpander lam) (hlam : 0 ≤ lam)
    (R : Finset G) :
    (∑ g ∈ R, (#{i | S.gen i * g ∈ R} : ℝ)) ≤
      r * (#R : ℝ) ^ 2 / Fintype.card G + lam * r * #R := by
  have h := abs_indicator_dotProduct_mulVec_sub_le S.cayleyMatrix_transpose
    (by positivity : 0 ≤ lam * r) S.cayleyMatrix_mulVec_one
    ((S.isExpander_iff_isSpectralBound lam).1 hS) R R
  have hlhs : EndpointMapMultigraph.indicator R ⬝ᵥ
      (S.cayleyMatrix *ᵥ EndpointMapMultigraph.indicator R) =
      ∑ g ∈ R, (#{i | S.gen i * g ∈ R} : ℝ) := by
    simp only [dotProduct, cayleyMatrix_mulVec, EndpointMapMultigraph.indicator, ite_mul, one_mul,
      zero_mul, sum_ite_mem, univ_inter, sum_boole]
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos_iff.2 ⟨1⟩
  have hR : (#R : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ R
  have h0 : 0 ≤ (#R : ℝ) * (1 - #R / Fintype.card G) := by
    have : (#R : ℝ) / Fintype.card G ≤ 1 := (div_le_one hn).2 hR
    have : (0 : ℝ) ≤ #R := Nat.cast_nonneg _
    nlinarith
  rw [hlhs, mul_assoc (lam * r), Real.mul_self_sqrt h0] at h
  have h1 : (#R : ℝ) * (1 - #R / Fintype.card G) ≤ #R := by
    have : (0 : ℝ) ≤ #R / Fintype.card G := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (#R)]
  have h2 := (abs_le.1 h).2
  have h3 : lam * r * ((#R : ℝ) * (1 - #R / Fintype.card G)) ≤ lam * r * #R :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (r : ℝ) * #R * #R / Fintype.card G = r * (#R : ℝ) ^ 2 / Fintype.card G := by ring
  linarith

end Cayley

end MathlibExt.Combinatorics.GoodLTC.SymmGen

end
