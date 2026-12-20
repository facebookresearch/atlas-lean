/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance.SquareAPI

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distance of the left-right Cayley expander code

Let `S` be a labelled symmetric generating family of size `r` of a finite group `G` whose Cayley
graph is a `λ`-expander (`SymmGen.IsExpander`, `λ ≥ 0`), and let `C ⊆ 𝔽₂^r` have relative distance
at least `δ ≥ 0`.

* **Sipser–Spielman bound.** A nonzero function `h` on the rooted left edges `(g, i)`, invariant
  under `(g, i) ↦ (gen i * g, invLabel i)` and whose view `i ↦ h g i` at every vertex lies in `C`,
  has $\sum_g \operatorname{wt}(h_g) \ge \delta (\delta - \lambda) \lvert G\rvert r$: the vertices
  `R` where `h` is nonzero have at least `δ r` neighbors in `R` each, so `|R| ≥ (δ - λ) |G|` by the
  expander mixing lemma (`SymmGen.IsExpander.sum_card_gen_mul_mem_le`).
* **Distance of the square code.** Every nonzero `f` in the square code has weight at least
  `δ² (δ - λ)` times the number of squares. For a rooted square `(g₀, i₀, j₀)` with
  `f [g₀, i₀, j₀] ≠ 0`, the row `i₀` of the local view at `g₀` is a nonzero word of `C`, so at
  least `δ r` column labels `j` have a nonzero slice `(g, i) ↦ f [g, i, j]`; each such slice
  satisfies the hypotheses of the Sipser–Spielman bound. This gives
  `δ² (δ - λ) |G| r²` rooted squares in the support; each square has exactly four rooted
  representatives and `|G| r² = 4 · #squares`. Only the left Cayley graph is used.

## Main results

* `SymmGen.IsExpander.mul_le_sum_hammingNorm`: the Sipser–Spielman bound.
* `SymmGen.IsExpander.le_hammingNorm_of_mem_squareCode`: the distance of the square code.

## References

* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inform. Theory 42 (1996).
* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Propositions 3.1 and 3.5.
-/

namespace MathlibExt.Combinatorics.GoodLTC.SymmGen

open Finset

variable {G : Type*} [Group G] {r : ℕ} {S : SymmGen G r} [Fintype G]

/-- **Distance bound for codewords on the edges of a Cayley expander.** Let $G$ be a finite group,
$(g_i)_{i < r}$ a labelled symmetric generating family of $G$ with involution $\iota$ of the labels
that is a $\lambda$-expander, with $\lambda \ge 0$, and $C \subseteq \mathbb{F}_2^r$ a linear code
whose nonzero codewords all have weight at least $\delta r$, with $\delta \ge 0$. Let
$h : G \to \mathbb{F}_2^r$ be nonzero, with $h(g) \in C$ and $h(g_i g)_{\iota(i)} = h(g)_i$ for
every $g \in G$ and every label $i$. Then
$\delta (\delta - \lambda) \lvert G\rvert r \le \sum_{g \in G} \operatorname{wt}(h(g))$, where
$\operatorname{wt}$ is the Hamming weight. -/
theorem IsExpander.mul_le_sum_hammingNorm {lam δ : ℝ} (hS : S.IsExpander lam) (hlam : 0 ≤ lam)
    (hδ : 0 ≤ δ) {C : Submodule (ZMod 2) (Fin r → ZMod 2)} (hC : RelDistAtLeast C δ)
    (h : G → Fin r → ZMod 2) (hinv : ∀ g i, h (S.gen i * g) (S.invLabel i) = h g i)
    (hmem : ∀ g, h g ∈ C) (hne : h ≠ 0) :
    δ * (δ - lam) * Fintype.card G * r ≤ ∑ g, (hammingNorm (h g) : ℝ) := by
  classical
  set n : ℝ := (Fintype.card G : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Fintype.card_pos
  set R : Finset G := univ.filter fun g => h g ≠ 0 with hR_def
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
  have hR0 : (0 : ℝ) < #R := by
    exact_mod_cast card_pos.2 ⟨g₀, by simpa [hR_def] using hg₀⟩
  have hwt : ∀ g ∈ R, δ * r ≤ hammingNorm (h g) := fun g hg =>
    hC _ (hmem g) (by simpa [hR_def] using hg)
  -- a nonzero entry `h g i` makes `gen i * g` a vertex of `R`
  have hnb : ∀ g, hammingNorm (h g) ≤ #{i | S.gen i * g ∈ R} := by
    intro g
    refine card_le_card fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and, hR_def] at hi ⊢
    intro h0
    exact hi (by rw [← hinv g i, h0]; rfl)
  have hsum : δ * r * #R ≤ ∑ g ∈ R, (hammingNorm (h g) : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hwt
  have hmix := hS.sum_card_gen_mul_mem_le hlam R
  have hsum' : ∑ g ∈ R, (hammingNorm (h g) : ℝ) ≤ ∑ g ∈ R, (#{i | S.gen i * g ∈ R} : ℝ) :=
    sum_le_sum fun g _ => by exact_mod_cast hnb g
  have htot : ∑ g ∈ R, (hammingNorm (h g) : ℝ) ≤ ∑ g, (hammingNorm (h g) : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp only [CharP.cast_eq_zero, mul_zero]; positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- `(δ - λ) |G| ≤ |R|`
  have hRn : (δ - lam) * n ≤ #R := by
    have h1 : δ * r * #R ≤ r * (#R : ℝ) ^ 2 / n + lam * r * #R := by linarith
    have h2 : δ * #R ≤ (#R : ℝ) ^ 2 / n + lam * #R := by
      rw [mul_div_assoc] at h1; nlinarith
    have h3 : δ ≤ #R / n + lam := by
      have : δ * #R ≤ (#R / n + lam) * #R := by
        rw [add_mul, div_mul_eq_mul_div, ← sq]; linarith
      exact le_of_mul_le_mul_right this hR0
    have := (le_div_iff₀ hn).1 (show δ - lam ≤ #R / n by linarith)
    linarith
  calc δ * (δ - lam) * n * r = δ * r * ((δ - lam) * n) := by ring
    _ ≤ δ * r * #R := by gcongr
    _ ≤ _ := hsum.trans htot

/-- **Distance of the left-right Cayley expander code.** Let $G$ be a finite group, $(g_i)_{i < r}$
a labelled symmetric generating family of $G$ that is a $\lambda$-expander, with $\lambda \ge 0$,
and $C \subseteq \mathbb{F}_2^r$ a linear code whose nonzero codewords all have weight at least
$\delta r$, with $\delta \ge 0$. Then every nonzero codeword of the left-right Cayley expander code
of $C$ has Hamming weight at least $\delta^2 (\delta - \lambda) N$, where $N$ is the number of
squares of the left-right Cayley complex. -/
theorem IsExpander.le_hammingNorm_of_mem_squareCode {lam δ : ℝ} (hS : S.IsExpander lam)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) {C : Submodule (ZMod 2) (Fin r → ZMod 2)}
    (hC : RelDistAtLeast C δ)
    {f : S.Square → ZMod 2} (hf : f ∈ S.squareCode C) (hf0 : f ≠ 0) :
    δ ^ 2 * (δ - lam) * Fintype.card S.Square ≤ hammingNorm f := by
  classical
  rcases le_or_gt δ lam with hle | hlt
  · have : δ ^ 2 * (δ - lam) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    exact (mul_nonpos_of_nonpos_of_nonneg this (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  set n : ℝ := (Fintype.card G : ℝ) with hn_def
  set c : ℝ := δ * (δ - lam) * n * r with hc_def
  have hc : 0 ≤ c := by
    rw [hc_def]
    have : 0 ≤ δ - lam := by linarith
    positivity
  -- the column labels `j` whose slice `(g, i) ↦ f [g, i, j]` is nonzero
  set J : Finset (Fin r) := univ.filter fun j => ∃ g, (fun i => S.localView f g i j) ≠ 0
    with hJ_def
  have hslice : ∀ j ∈ J, c ≤ ∑ g, (hammingNorm fun i => S.localView f g i j : ℝ) := by
    intro j hj
    obtain ⟨g₀, hg₀⟩ := (mem_filter.1 hj).2
    refine hS.mul_le_sum_hammingNorm hlam hδ hC (fun g i => S.localView f g i j) ?_
      (fun g => (hf g).2 j) ?_
    · intro g i
      simp
    · intro h0
      exact hg₀ (congrFun h0 g₀)
  -- a nonzero row gives at least `δ r` such labels
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hf0
  obtain ⟨g₀, i₀, j₀, rfl⟩ := S.mkSquare_surjective q
  have hrow : δ * r ≤ #J := by
    have hw : S.localView f g₀ i₀ ≠ 0 := fun h0 => hq (congrFun h0 j₀)
    refine (hC _ ((hf g₀).1 i₀) hw).trans (Nat.cast_le.2 (card_le_card ?_))
    intro j hj
    simp only [hJ_def, mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨g₀, fun h0 => hj (congrFun h0 i₀)⟩
  have hN : δ * r * c ≤ (#{s : G × Fin r × Fin r | f (S.mkSquare s.1 s.2.1 s.2.2) ≠ 0} : ℝ) := by
    rw [S.card_rooted_support_eq_sum]
    calc δ * r * c ≤ #J * c := by gcongr
      _ = ∑ j ∈ J, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, ∑ g, (hammingNorm fun i => S.localView f g i j : ℝ) := sum_le_sum hslice
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h4 : (#{s : G × Fin r × Fin r | f (S.mkSquare s.1 s.2.1 s.2.2) ≠ 0} : ℝ) =
      4 * hammingNorm f := by
    exact_mod_cast S.card_rooted_support_eq f
  have hsq : n * r ^ 2 = 4 * Fintype.card S.Square := by
    rw [hn_def]; exact_mod_cast S.card_mul_sq_eq_four_mul_card_square
  calc δ ^ 2 * (δ - lam) * Fintype.card S.Square = δ ^ 2 * (δ - lam) * (n * r ^ 2) / 4 := by
        rw [hsq]; ring
    _ = δ * r * c / 4 := by rw [hc_def]; ring
    _ ≤ _ := by linarith

end MathlibExt.Combinatorics.GoodLTC.SymmGen

end
