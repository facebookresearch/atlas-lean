/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.PSeries
import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityDensityIndependentSet

/-!
# Vertex-cover Euler product for the coprimality density

For a graph on at least two vertices, with each edge oriented from its smaller to its larger
endpoint, the coprimality density equals the Euler product of the independent-set sums over any
vertex cover. At complex exponents the factors minus one are absolutely summable if the real part
of the sum of the exponents over every subset of at least two non-isolated vertices exceeds one.

## References

* László Tóth, *On the Asymptotic Density of k-tuples of Positive Integers with Pairwise
  Non-Coprime Components*, Journal of Integer Sequences 27 (2024), Article 24.8.5, pp. 1–23,
  Theorem 7, equation (19) and its convergence clause (p. 9), and Theorem 9 (p. 10).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Toth/toth27.pdf>
* The finite weighted inclusion–exclusion uses the independent-set expansion in
  `MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityDensityIndependentSet`.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

open CoprimalityDensityIndependentSet

/-- **Independent-set sums through a vertex cover.** Let $R$ be a commutative ring,
$z_0, \dots, z_{k-1} \in R$, $E$ a set of ordered pairs of elements of $\{0, \dots, k-1\}$, and
$J$ a vertex cover of $E$, that is, every pair of $E$ has an entry in $J$. Call a set independent if
no pair of $E$ has both entries in it, and let $N(L)$ be the set of $i$ with $(l, i) \in E$ or
$(i, l) \in E$ for some $l \in L$. Then
$$\sum_{S \text{ independent}} \prod_{i \in S} z_i \prod_{i \notin S} (1 - z_i) =
\sum_{\substack{L \subseteq J \\ L \text{ independent}}} \prod_{l \in L} z_l
\prod_{i \in (J \setminus L) \cup (N(L) \setminus J)} (1 - z_i). $$ -/
public theorem sum_independent_weight_eq_sum_vertex_cover {k : ℕ} {R : Type*} [CommRing R]
    (E : Finset (Fin k × Fin k)) (J : Finset (Fin k))
    (hJ : ∀ e ∈ E, e.1 ∈ J ∨ e.2 ∈ J) (z : Fin k → R) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin k) => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)),
        (∏ i ∈ S, z i) * ∏ i ∈ univ \ S, (1 - z i) =
      ∑ L ∈ J.powerset.filter (fun L => ∀ e ∈ E, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
        (∏ l ∈ L, z l) *
          ∏ i ∈ (J \ L) ∪ ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E) \ J),
            (1 - z i) := by
  classical
  let independent (S : Finset (Fin k)) := ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)
  have hmaps : ∀ S ∈ univ.filter independent, S ∩ J ∈ J.powerset.filter independent := by
    intro S hS
    rw [mem_filter, mem_powerset]
    refine ⟨inter_subset_right, fun e he hcon => ?_⟩
    exact (mem_filter.mp hS).2 e he ⟨(mem_inter.mp hcon.1).1, (mem_inter.mp hcon.2).1⟩
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun S => (∏ i ∈ S, z i) * ∏ i ∈ univ \ S, (1 - z i))]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨hLJ, hLind⟩ := mem_filter.mp hL
  rw [mem_powerset] at hLJ
  let N := univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E
  let B := (J \ L) ∪ (N \ J)
  have hLB : Disjoint L B := by
    rw [disjoint_left]
    intro i hi hiB
    rcases mem_union.mp hiB with h | h
    · exact (mem_sdiff.mp h).2 hi
    · exact (mem_sdiff.mp h).2 (hLJ hi)
  have hfiber : (univ.filter independent).filter (fun S => S ∩ J = L) =
      univ.filter (fun S => L ⊆ S ∧ Disjoint S B) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hS, hSL⟩
      refine ⟨by rw [← hSL]; exact inter_subset_left, disjoint_left.mpr ?_⟩
      intro i hiS hiB
      rcases mem_union.mp hiB with hi | hi
      · exact (mem_sdiff.mp hi).2 (hSL ▸ mem_inter.mpr ⟨hiS, (mem_sdiff.mp hi).1⟩)
      · obtain ⟨-, l, hl, h⟩ := mem_filter.mp (mem_sdiff.mp hi).1
        have hlS := mem_inter.mp (hSL.symm ▸ hl) |>.1
        rcases h with he | he
        · exact hS (l, i) he ⟨hlS, hiS⟩
        · exact hS (i, l) he ⟨hiS, hlS⟩
    · rintro ⟨hLS, hSB⟩
      have hmem : ∀ {i}, i ∈ S → i ∈ J → i ∈ L := by
        intro i hiS hiJ
        by_contra hiL
        exact disjoint_left.mp hSB hiS (mem_union_left _ (mem_sdiff.mpr ⟨hiJ, hiL⟩))
      have hfree : ∀ {i}, i ∈ S → i ∈ N → i ∈ L := by
        intro i hiS hiN
        by_cases hiJ : i ∈ J
        · exact hmem hiS hiJ
        · exact (disjoint_left.mp hSB hiS (mem_union_right _ (mem_sdiff.mpr ⟨hiN, hiJ⟩))).elim
      refine ⟨?_, Subset.antisymm (fun i hi => hmem (mem_inter.mp hi).1 (mem_inter.mp hi).2)
        (fun i hi => mem_inter.mpr ⟨hLS hi, hLJ hi⟩)⟩
      intro e he hends
      apply hLind e he
      rcases hJ e he with heJ | heJ
      · have hl := hmem hends.1 heJ
        exact ⟨hl, hfree hends.2 (mem_filter.mpr ⟨mem_univ _, e.1, hl, Or.inl he⟩)⟩
      · have hl := hmem hends.2 heJ
        exact ⟨hfree hends.1 (mem_filter.mpr ⟨mem_univ _, e.2, hl, Or.inr he⟩), hl⟩
  rw [hfiber]
  exact sum_weight_with_prescribed_vertices L B hLB z

-- The finite combinatorial argument also applies without the hypotheses on `k` and `E`.
set_option linter.unusedVariables false in
/-- **Vertex-cover Euler product for the coprimality density.** Let $k \ge 2$, let $E$ be a set of
pairs $(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set
$E$, and let $A_G$ be its coprimality density. Let $J \subseteq \{1, \dots, k\}$ be a vertex cover
of $G$, that is, every edge of $E$ has an endpoint in $J$. For $L \subseteq J$ let $N(L)$ be the
set of vertices adjacent to some vertex of $L$. Then
$$A_G = \prod_p \sum_{L} \left(\frac{1}{p}\right)^{|L|}
\left(1 - \frac{1}{p}\right)^{|J \setminus L| + |N(L) \setminus J|},$$
where the product runs over all primes $p$ and the sum over all independent sets $L \subseteq J$
of $G$, that is, subsets of $J$ such that no edge of $E$ has both endpoints in $L$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 9 (`jis-2024-24.8.5-thm-9`). -/
public theorem coprimalityDensity_eq_vertex_cover_product {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    (J : Finset (Fin k)) (hJ : ∀ e ∈ E, e.1 ∈ J ∨ e.2 ∈ J) :
    coprimalityDensity E =
      ∏' p : Nat.Primes, ∑ L ∈ J.powerset.filter (fun L => ∀ e ∈ E, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
        (1 / ((p : ℕ) : ℝ)) ^ L.card * (1 - 1 / ((p : ℕ) : ℝ)) ^
          ((J \ L).card + ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E) \ J).card) := by
  rw [coprimalityDensity_eq_independent_subset_product E]
  apply tprod_congr
  intro p
  let x := 1 / ((p : ℕ) : ℝ)
  have h := sum_independent_weight_eq_sum_vertex_cover E J hJ (fun _ => x)
  simp only [prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun L _ => ?_
  rw [card_union_of_disjoint]
  exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi').2 (mem_sdiff.mp hi).1

-- The argument uses distinct endpoints, not the ambient lower bound on `k`.
set_option linter.unusedVariables false in
/-- **Absolute convergence of the vertex-cover Euler product.** Let $k \ge 2$, let $E$ be a set of
pairs $(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set
$E$, and let $J$ be a vertex cover of $G$, that is, every edge of $E$ has an endpoint in $J$. For
$L \subseteq J$ let $N(L)$ be the set of vertices adjacent to some vertex of $L$. For complex
numbers $s = (s_1, \dots, s_k)$ and a prime $p$ put
$$D'_{G,p}(s) = \sum_{L} \prod_{\ell \in L} p^{-s_\ell}
\prod_{i \in (J \setminus L) \cup (N(L) \setminus J)} \left(1 - p^{-s_i}\right),$$
the sum running over all independent sets $L \subseteq J$ of $G$, that is, subsets of $J$ such that
no edge of $E$ has both endpoints in $L$. Suppose that $\operatorname{Re} \sum_{i \in T} s_i > 1$
for every set $T$ of at least two vertices each of which lies on some edge of $E$. Then
$\sum_p |D'_{G,p}(s) - 1| < \infty$, the sum running over all primes $p$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 7 (`jis-2024-24.8.5-thm-7`). -/
public theorem coprimality_euler_factor_summable {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    (J : Finset (Fin k)) (hJ : ∀ e ∈ E, e.1 ∈ J ∨ e.2 ∈ J) (s : Fin k → ℂ)
    (hs : ∀ T : Finset (Fin k), (∀ i ∈ T, ∃ e ∈ E, e.1 = i ∨ e.2 = i) → 2 ≤ T.card →
      1 < (∑ i ∈ T, s i).re) :
    Summable fun p : Nat.Primes =>
      ‖(∑ L ∈ J.powerset.filter (fun L => ∀ e ∈ E, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
          (∏ l ∈ L, ((p : ℕ) : ℂ) ^ (-s l)) *
            ∏ i ∈ (J \ L) ∪ ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E) \ J),
              (1 - ((p : ℕ) : ℂ) ^ (-s i))) - 1‖ := by
  classical
  let V (F : Finset (Fin k × Fin k)) := univ.filter fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i
  let term (F : Finset (Fin k × Fin k)) (p : Nat.Primes) : ℂ :=
    (-1 : ℂ) ^ F.card * ∏ i ∈ V F, ((p : ℕ) : ℂ) ^ (-s i)
  have hnorm (F : Finset (Fin k × Fin k)) (p : Nat.Primes) :
      ‖term F p‖ = ((p : ℕ) : ℝ) ^ (-(∑ i ∈ V F, s i).re) := by
    have hp := p.property.pos
    simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod,
      Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (Nat.cast_pos.mpr hp)]
  have hsum (F : Finset (Fin k × Fin k)) (hF : F ∈ E.powerset.erase ∅) :
      Summable fun p => ‖term F p‖ := by
    obtain ⟨hFne, hFE⟩ := mem_erase.mp hF
    rw [mem_powerset] at hFE
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hFne
    have hcard : 2 ≤ (V F).card := by
      have hne : e.1 ≠ e.2 := (hE e (hFE he)).ne
      calc
        2 = ({e.1, e.2} : Finset (Fin k)).card := (card_pair hne).symm
        _ ≤ (V F).card := card_le_card (by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          exact mem_filter.mpr ⟨mem_univ _, e, he, hi.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩)
    have h := hs (V F) (fun i hi => by
      obtain ⟨-, e', he', h'⟩ := mem_filter.mp hi
      exact ⟨e', hFE he', h'⟩) hcard
    simp only [hnorm]
    exact (Real.summable_nat_rpow.mpr (by linarith only [h])).comp_injective Subtype.val_injective
  have hbound : Summable fun p => ∑ F ∈ E.powerset.erase ∅, ‖term F p‖ :=
    summable_sum fun F hF => hsum F hF
  refine hbound.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  let z (i : Fin k) := ((p : ℕ) : ℂ) ^ (-s i)
  rw [← sum_independent_weight_eq_sum_vertex_cover E J hJ z,
    ← sum_edges_eq_sum_independent_weighted E z]
  change ‖(∑ F ∈ E.powerset, term F p) - 1‖ ≤ _
  have hzero : term ∅ p = 1 := by simp [term, V]
  rw [← sum_erase_add _ _ (mem_powerset.mpr (empty_subset E)), hzero, add_sub_cancel_right]
  exact norm_sum_le _ _

end

end MetaMathlibExt
