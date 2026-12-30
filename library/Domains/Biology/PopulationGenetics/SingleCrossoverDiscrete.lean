/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProductMarginal
public import MathlibExt.Combinatorics.IntervalCuts
public import MathlibExt.Algebra.BigOperators.PowersetDisjointUnion
public import MathlibExt.Order.IncidenceAlgebra.MoebiusInversion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option

import Mathlib.Tactic

/-!
# Haldane linearisation and diagonalisation of discrete-time single-crossover recombination

Sites `0, 1, …, n` (`Fin (n + 1)`) carry types from finite sets `X 0, …, X n`, and the `n` links
`k : Fin n` between neighbouring sites (link `k` between sites `k` and `k + 1`, the source's
`α = k + 1/2`) form the set `L`. A population is a probability distribution `p` on the type
space `X 0 × ⋯ × X n`, written as a vector of type frequencies. A set `G` of links cuts the sites
into the runs `J_0^G, …, J_{|G|}^G` of consecutive sites that no link of `G` separates
(`blocks G`); the links inside a run form the segments `I_0^G, …, I_{|G|}^G` of `G`
(`innerCuts`). These come from `MathlibExt.Combinatorics.IntervalCuts`, whose points and cuts
are the sites and links here. The recombinator `R_G(p)` (`recombinator`) is the product of the
marginals of `p` on the runs of `G`; `R_k = R_{{k}}` is the product of the marginals before and
after link `k`, and `R_G` is the composition of the `R_k`, `k ∈ G` (`recombinator_insert`). With
a probability `ρ_k > 0` of a crossover at link `k` and `∑_k ρ_k ≤ 1`, one generation of
single-crossover recombination is `Φ(p) = p + ∑_k ρ_k (R_k(p) - p)` (`recombinationStep`).

The linkage-disequilibrium operators `T_G = ∑_{H ⊇ G} (-1)^{|H \ G|} R_H` (`ldOperator`) are
Möbius inverse to the recombinators (`recombinator_eq_sum_ldOperator`), and they linearise the
dynamics: `T_G(Φ(p)) = ∑_{K ⊇ G} z(G, K) T_K(p)` (`ldOperator_recombinationStep`) with the
explicit coefficients
`z(G, K) = ∑_{G ⊆ H ⊆ K} (-1)^{|H \ G|} ∏_{B ∈ blocks H} (1 - ∑_{k ∈ I_B \ K} ρ_k)`
(`linCoeff`), which factorise over the segments of `G` (`linCoeff_eq_prod`). The system is
triangular, with diagonal entries `z(G, G) = λ_G = ∏_{B ∈ blocks G} (1 - ∑_{k ∈ I_B} ρ_k)`
(`linCoeff_self`, `eigenvalue`), the probability that independent single-crossover events, one
in each block of `G`, all avoid the segments of their blocks (`eigenvalue_eq_sum`), and
`λ_G < λ_H` for `G ⊊ H` (`eigenvalue_lt_eigenvalue`).
The operators `U_G = ∑_{H ⊇ G} c(G, H) T_H` (`eigenOperator`), with `c` determined recursively
(`eigenCoeff`), diagonalise it: `U_G(Φ(p)) = λ_G U_G(p)` (`eigenOperator_recombinationStep`).
Inverting the transformation (`invCoeff`, `ldOperator_eq_sum_invCoeff`) gives the solution
`Φ^t(p) = ∑_G a_G(t) R_G(p)` (`iterate_eq_sum_solutionCoeff`), and the convergence of `Φ^t(p)`
to the linkage equilibrium `R_L(p)`, the product of the one-site marginals of `p`, exponentially
fast in the variation norm (`exists_sum_abs_iterate_sub_le`). If every segment of `G` contains at
most two links, `T_G` itself is an eigenvector (`ldOperator_recombinationStep_of_card_le_two`).

## Main definitions

* `recombinator G p`, `recombinationStep ρ p`, `ldOperator G p`: `R_G(p)`, `Φ(p)` and `T_G(p)`.
* `linCoeff ρ G K`, `linCoeffIn ρ B G K`: the coefficients `z(G, K)` of the linearisation, for
  the whole system and for the subsystem of the sites in `B`.
* `eigenvalue ρ G`, `eigenCoeff ρ G H`, `invCoeff ρ G H`, `eigenOperator ρ G p`: `λ_G`,
  `c(G, H)`, `c*(G, H)` and `U_G(p)`.
* `solutionCoeff ρ G t`: the coefficient functions `a_G(t)` of the solution.

## Main results

* `haldane_linearisation_diagonalisation`: for `ρ_k > 0` at every link and `∑_k ρ_k ≤ 1`, the
  source's results: the recombinators and their Möbius inversion, the linearisation with
  `z(∅, ∅) = 1 - ∑_k ρ_k` and its factorisation over the segments, the eigenvalues and their
  strict ordering, the recursions for `c` and `c*`, the diagonalisation, the solution, the
  linkage-disequilibrium operators that are already eigenvectors, and the convergence to linkage
  equilibrium (the source's Proposition 1 (composition, eq. (6)), eqs. (2), (3), (10), (11), (14),
  Theorem 5, eq. (42), Lemma 5, Theorem 6, eq. (46) with Theorem 8, Theorem 7 and Proposition 7).

## Conventions

Populations are real vectors `p : (∀ i, X i) → ℝ`, so that signed combinations such as `T_G(p)`
are vectors too; a probability distribution is a nonnegative vector of total mass `1`. The
identities hold for every vector of total mass `1`; the main theorem states them for probability
distributions, as the source does. The coefficient `c(G, H)` is set to `0` unless `G ⊆ H`,
and likewise `c*(G, H)`; the source uses them only for `G ⊆ H`. The convergence is stated with
the variation norm `∑_x |q(x)|` of the source's proof of Proposition 7.

## References

* U. von Wangenheim, E. Baake and M. Baake, *Single-crossover recombination in discrete time*,
  J. Math. Biol. 60 (2010), 727–760, doi:10.1007/s00285-009-0277-4; arXiv:0906.1678. Numbering
  as in arXiv:0906.1678v1.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SingleCrossoverDiscrete

open Finset MathlibExt.Probability.FiniteProductMarginal MathlibExt.Combinatorics.IntervalCuts
  MathlibExt.Algebra.BigOperators.PowersetDisjointUnion

variable {n : ℕ}

/-! ### Recombinators and the single-crossover recombination step -/

variable {X : Fin (n + 1) → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- **Recombinator.** A population is a vector `p` of type frequencies on the type space
`X 0 × ⋯ × X n`, a probability distribution when it is nonnegative with total mass `1`. For a
set `G` of links, `recombinator G p` is the product of the marginals of `p` on the blocks into
which the links of `G` cut the sites, `R_G(p)(x) = ∏_{B ∈ blocks G} marginalAt B p x`; for a
probability distribution `p` this is the product measure `(π_{J_0^G} p) ⊗ ⋯ ⊗ (π_{J_{|G|}^G} p)`
of these marginals (von Wangenheim, Baake and Baake 2010, eqs. (2) and (3), where `R_G` is the
composition of the `R_α`, `α ∈ G`, and Proposition 2). -/
def recombinator (G : Finset (Fin n)) (p : (∀ i, X i) → ℝ) : (∀ i, X i) → ℝ :=
  fun x => ∏ B ∈ blocks G, marginalAt B p x

/-- **Recombinator of a subsystem.** For a set `B` of sites and a set `F` of links,
`subRecombinator B F p x` is the product of the marginals of `p` on the blocks into which `F`
cuts `B`; for `B` all sites it is `recombinator F p`. -/
def subRecombinator (B : Finset (Fin (n + 1))) (F : Finset (Fin n)) (p : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) : ℝ :=
  ∏ C ∈ blocksIn B F, marginalAt C p x

/-- **Single-crossover recombination step.** For crossover probabilities `ρ k` at the links
`k`, one generation of single-crossover recombination maps a population `p` to
`Φ(p) = p + ∑_k ρ_k (R_k(p) - p)`, where `R_k = recombinator {k}` (von Wangenheim, Baake and
Baake 2010, eq. (14)). -/
def recombinationStep (ρ : Fin n → ℝ) (p : (∀ i, X i) → ℝ) : (∀ i, X i) → ℝ :=
  p + ∑ k, ρ k • (recombinator {k} p - p)

/-- **Linkage-disequilibrium operator.** For a set `G` of links,
`T_G(p) = ∑_{H ⊇ G} (-1)^{|H \ G|} R_H(p)` (von Wangenheim, Baake and Baake 2010, eq. (10)). -/
def ldOperator (G : Finset (Fin n)) (p : (∀ i, X i) → ℝ) : (∀ i, X i) → ℝ :=
  ∑ H with G ⊆ H, ((-1 : ℝ) ^ #(H \ G)) • recombinator H p

-- `R_k` is the product of the marginals left and right of link `k`.
theorem recombinator_singleton (k : Fin n) (p : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    recombinator {k} p x =
      marginalAt (lowerPart k univ) p x * marginalAt (upperPart k univ) p x := by
  rw [recombinator, blocks_singleton, prod_pair (lowerPart_ne_upperPart (mem_innerCuts_univ k))]

theorem recombinator_empty (p : (∀ i, X i) → ℝ) : recombinator ∅ p = p := by
  funext x
  rw [recombinator, blocks_empty, prod_singleton, marginalAt_univ]

-- `R_L(p)` is the product of the one-site marginals of `p`.
theorem recombinator_univ (p : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    recombinator univ p x = ∏ i, marginalAt {i} p x := by
  rw [recombinator, blocks_univ, prod_image (fun i _ j _ h => singleton_injective h)]

theorem recombinator_eq_subRecombinator (G : Finset (Fin n)) (p : (∀ i, X i) → ℝ) :
    recombinator G p = subRecombinator univ G p := rfl

private theorem pairwiseDisjoint_blocks (G : Finset (Fin n)) :
    ((blocks G : Finset (Finset (Fin (n + 1)))) : Set (Finset (Fin (n + 1)))).PairwiseDisjoint
      id :=
  pairwiseDisjoint_blocksIn univ G

-- Marginals of a recombined population.
theorem marginalAt_recombinator (G : Finset (Fin n)) (p : (∀ i, X i) → ℝ)
    (D : Finset (Fin (n + 1))) (x : ∀ i, X i) :
    marginalAt D (recombinator G p) x = ∏ B ∈ blocks G, marginalAt (B ∩ D) p x :=
  marginalAt_prod_marginalAt (pairwiseDisjoint_blocks G) (exists_mem_blocks G) p D x

-- For a weight of total mass `1`, the product over the blocks of `G` of the marginals on their
-- intersections with `D` is the product over the blocks into which `G` cuts `D`.
theorem prod_marginalAt_inter {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (G : Finset (Fin n))
    (D : Finset (Fin (n + 1))) (x : ∀ i, X i) :
    ∏ B ∈ blocks G, marginalAt (B ∩ D) p x = subRecombinator D G p x := by
  have himage : blocksIn D G =
      ((blocks G).filter fun B => (B ∩ D).Nonempty).image fun B => B ∩ D := by
    ext C
    simp only [mem_blocksIn, mem_image, mem_filter, mem_blocks]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨univ.filter (Uncut G i), ⟨⟨i, rfl⟩, i, by simp [hi, uncut_refl]⟩, ?_⟩
      ext j
      simp [and_comm]
    · rintro ⟨B, ⟨⟨j, rfl⟩, i, hi⟩, rfl⟩
      simp only [mem_inter, mem_filter, mem_univ, true_and] at hi
      refine ⟨i, hi.2, ?_⟩
      ext l
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      exact ⟨fun h => ⟨hi.1.trans h.2, h.1⟩, fun h => ⟨h.2, hi.1.symm.trans h.1⟩⟩
  rw [subRecombinator, himage, prod_image, prod_filter_of_ne]
  · intro B _ hB
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, marginalAt_empty, hp] at hB
    exact hB rfl
  · intro B hB B' hB' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hB hB'
    obtain ⟨i, hi⟩ := hB.2
    have h' : B ∩ D = B' ∩ D := h
    have hi' : i ∈ B' ∩ D := h' ▸ hi
    exact eq_of_mem_blocksIn hB.1 hB'.1 (mem_inter.1 hi).1 (mem_inter.1 hi').1


-- **Composition of recombinators.** For a weight of total mass `1`, recombining at the links of `G`
-- and then at link `k` is recombining at the links of `insert k G`.
theorem recombinator_insert {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (k : Fin n)
    (G : Finset (Fin n)) : recombinator (insert k G) p = recombinator {k} (recombinator G p) := by
  funext x
  have hkG : ({k} : Finset (Fin n)) ⊆ insert k G := by simp
  rw [recombinator, prod_blocks_eq_prod_prod hkG, recombinator]
  refine prod_congr rfl fun D hD => ?_
  rw [marginalAt_recombinator, prod_marginalAt_inter hp, subRecombinator,
    blocksIn_eq_blocksIn_inter hD, blocksIn_eq_blocksIn_inter hD G]
  congr 2
  ext l
  simp only [mem_inter, mem_insert, and_congr_left_iff, or_iff_right_iff_imp]
  intro hl hlk
  exact absurd (hlk ▸ hl) (disjoint_left.1 (disjoint_innerCuts hD) (mem_singleton_self k))

theorem recombinator_nonneg {p : (∀ i, X i) → ℝ} (hp : ∀ y, 0 ≤ p y) (G : Finset (Fin n))
    (x : ∀ i, X i) : 0 ≤ recombinator G p x :=
  prod_nonneg fun _ _ => Finset.sum_nonneg fun y _ => hp y

theorem sum_recombinator {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (G : Finset (Fin n)) :
    ∑ x, recombinator G p x = 1 := by
  simp only [recombinator]
  rw [sum_prod_marginalAt (pairwiseDisjoint_blocks G) (exists_mem_blocks G), hp, one_pow]

theorem recombinationStep_apply (ρ : Fin n → ℝ) (p : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    recombinationStep ρ p x = (1 - ∑ k, ρ k) * p x + ∑ k, ρ k * recombinator {k} p x := by
  simp only [recombinationStep, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, mul_sub, sum_sub_distrib, sub_mul, one_mul, ← sum_mul]
  ring

-- The recombination step maps probability distributions to probability distributions.
theorem recombinationStep_nonneg {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {p : (∀ i, X i) → ℝ} (hp : ∀ y, 0 ≤ p y) (x : ∀ i, X i) : 0 ≤ recombinationStep ρ p x := by
  rw [recombinationStep_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hρ1) (hp x))
    (sum_nonneg fun k _ => mul_nonneg (hρ k) (recombinator_nonneg hp _ x))

theorem sum_recombinationStep (ρ : Fin n → ℝ) {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) :
    ∑ x, recombinationStep ρ p x = 1 := by
  simp only [recombinationStep_apply, sum_add_distrib, ← mul_sum, hp]
  rw [sum_comm]
  simp only [← mul_sum, sum_recombinator hp, mul_one]
  ring

-- Marginal of a single-link recombinator on a block of `H`.
theorem marginalAt_recombinator_singleton {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1)
    (k : Fin n) (B : Finset (Fin (n + 1))) (x : ∀ i, X i) :
    marginalAt B (recombinator {k} p) x = subRecombinator B {k} p x := by
  rw [marginalAt_recombinator, prod_marginalAt_inter hp]

theorem subRecombinator_empty {B : Finset (Fin (n + 1))} (hB : B.Nonempty) (p : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) : subRecombinator B ∅ p x = marginalAt B p x := by
  rw [subRecombinator, blocksIn_empty hB, prod_singleton]

theorem subRecombinator_singleton_of_notMem {H : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks H) {k : Fin n} (hk : k ∉ innerCuts B) (p : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) : subRecombinator B {k} p x = marginalAt B p x := by
  rw [subRecombinator, blocksIn_singleton_of_notMem hB hk, prod_singleton]

-- **Marginal of the recombination step on a block.** For a weight of total mass `1` and a block `B`
-- of `H`, `π_B Φ(p) = (1 - ∑_{k ∈ I_B} ρ_k) π_B p + ∑_{k ∈ I_B} ρ_k R^B_k(π_B p)`, where `I_B` are
-- the links inside `B` and `R^B_k` is the recombinator of the subsystem `B`.
theorem marginalAt_recombinationStep {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1)
    (ρ : Fin n → ℝ) {H : Finset (Fin n)} {B : Finset (Fin (n + 1))} (hB : B ∈ blocks H)
    (x : ∀ i, X i) :
    marginalAt B (recombinationStep ρ p) x =
      (1 - ∑ k ∈ innerCuts B, ρ k) * subRecombinator B ∅ p x +
        ∑ k ∈ innerCuts B, ρ k * subRecombinator B {k} p x := by
  have hlin : marginalAt B (recombinationStep ρ p) x =
      marginalAt B p x + ∑ k, ρ k * (subRecombinator B {k} p x - marginalAt B p x) := by
    rw [recombinationStep, marginalAt_add, marginalAt_sum, Pi.add_apply, Finset.sum_apply]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [marginalAt_smul, marginalAt_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      marginalAt_recombinator_singleton hp]
  rw [hlin, subRecombinator_empty (nonempty_of_mem_blocksIn hB),
    ← sum_filter_add_sum_filter_not univ (fun k => k ∈ innerCuts B)]
  have hout : ∑ k ∈ univ.filter (fun k => k ∉ innerCuts B),
      ρ k * (subRecombinator B {k} p x - marginalAt B p x) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_filter] at hk
    rw [subRecombinator_singleton_of_notMem hB hk.2, sub_self, mul_zero]
  rw [hout, add_zero, filter_mem_eq_inter, univ_inter]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

-- Products over the blocks of `H` of subsystem recombinators assemble into a recombinator.
theorem prod_subRecombinator_inter (H E : Finset (Fin n)) (p : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    ∏ B ∈ blocks H, subRecombinator B (E ∩ innerCuts B) p x = recombinator (H ∪ E) p x := by
  rw [recombinator, prod_blocks_eq_prod_prod subset_union_left]
  refine prod_congr rfl fun B hB => ?_
  rw [subRecombinator, blocksIn_eq_blocksIn_inter hB (H ∪ E), union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.1 (disjoint_innerCuts hB), empty_union]

-- **Möbius inversion.** `R_H = ∑_{K ⊇ H} T_K` (von Wangenheim, Baake and Baake 2010, eq. (11)).
theorem recombinator_eq_sum_ldOperator (H : Finset (Fin n)) (p : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) : recombinator H p x = ∑ K with H ⊆ K, ldOperator K p x := by
  have hIci : ∀ s : Finset (Fin n), Ici s = univ.filter (s ⊆ ·) := fun s => by ext; simp
  have h := (MathlibExt.Order.IncidenceAlgebra.MoebiusInversion.moebius_inversion_dual_iff
    (𝕜 := ℝ) (fun K => ldOperator K p x) (fun K => recombinator K p x)).2 (fun s => ?_) H
  · rw [h, hIci]
  · rw [ldOperator, Finset.sum_apply, hIci]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    rw [MathlibExt.Order.IncidenceAlgebra.MoebiusInversion.mu_finset_of_subset ht.2,
      Pi.smul_apply, smul_eq_mul]


/-! ### Linearisation -/

-- The coefficient of `R^B_F(π_B p)` in `π_B Φ(p)` for a block `B`: `1 - ∑_{k ∈ I_B} ρ_k` for `F =
-- ∅`, `ρ_k` for `F = {k}`, and `0` otherwise.
private def stepWeight (ρ : Fin n → ℝ) (B : Finset (Fin (n + 1))) (F : Finset (Fin n)) : ℝ :=
  if F = ∅ then 1 - ∑ k ∈ innerCuts B, ρ k else if #F = 1 then ∑ k ∈ F, ρ k else 0

private theorem sum_powerset_stepWeight_mul (ρ : Fin n → ℝ) (B : Finset (Fin (n + 1)))
    (S : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    ∑ F ∈ S.powerset, stepWeight ρ B F * g F =
      (1 - ∑ k ∈ innerCuts B, ρ k) * g ∅ + ∑ k ∈ S, ρ k * g {k} := by
  have hsplit : ∀ F : Finset (Fin n), stepWeight ρ B F * g F =
      (if F = ∅ then (1 - ∑ k ∈ innerCuts B, ρ k) * g F else 0) +
        (if #F = 1 then (∑ k ∈ F, ρ k) * g F else 0) := by
    intro F
    unfold stepWeight
    by_cases h0 : F = ∅
    · subst h0
      simp
    · simp [h0]
  simp only [hsplit, sum_add_distrib]
  congr 1
  · rw [sum_ite_eq' S.powerset ∅ (fun F => (1 - ∑ k ∈ innerCuts B, ρ k) * g F)]
    simp
  · rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
    simp

-- **Recombinators of the next generation.** For a weight `p` of total mass `1` and a set `H` of
-- links, `R_H(Φ(p)) = ∑_{K ⊇ H} μ_K(H) T_K(p)` with `μ_K(H) = ∏_{B ∈ blocks H} (1 - ∑_{k ∈ I_B \ K}
-- ρ_k)`.
theorem recombinator_recombinationStep {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1)
    (ρ : Fin n → ℝ) (H : Finset (Fin n)) (x : ∀ i, X i) :
    recombinator H (recombinationStep ρ p) x =
      ∑ K with H ⊆ K, (∏ B ∈ blocks H, (1 - ∑ k ∈ innerCuts B \ K, ρ k)) *
        ldOperator K p x := by
  have hdisj : ((blocks H : Finset (Finset (Fin (n + 1)))) :
      Set (Finset (Fin (n + 1)))).PairwiseDisjoint innerCuts := fun B hB B' hB' hne =>
    disjoint_innerCuts_of_mem_blocksIn hB hB' hne
  -- (a) the marginals of `Φ(p)` on the blocks of `H`
  have ha : recombinator H (recombinationStep ρ p) x = ∏ B ∈ blocks H,
      ∑ F ∈ (innerCuts B).powerset, stepWeight ρ B F * subRecombinator B F p x := by
    refine prod_congr rfl fun B hB => ?_
    rw [marginalAt_recombinationStep hp ρ hB, sum_powerset_stepWeight_mul]
  -- (b) expand the product, (c) assemble recombinators, (d) Möbius inversion
  rw [ha, prod_sum_powerset_eq_sum_powerset_biUnion _ _ hdisj, biUnion_innerCuts_blocks]
  have hc : ∀ E ∈ (univ \ H).powerset,
      ∏ B ∈ blocks H, stepWeight ρ B (E ∩ innerCuts B) * subRecombinator B (E ∩ innerCuts B) p x
        = ∑ K with H ∪ E ⊆ K,
          (∏ B ∈ blocks H, stepWeight ρ B (E ∩ innerCuts B)) * ldOperator K p x := by
    intro E _
    rw [prod_mul_distrib, prod_subRecombinator_inter, recombinator_eq_sum_ldOperator, mul_sum]
  rw [sum_congr rfl hc]
  -- (e) exchange the sums
  rw [sum_comm' (t' := univ.filter (H ⊆ ·)) (s' := fun K => (K \ H).powerset)]
  · refine sum_congr rfl fun K hK => ?_
    rw [mem_filter] at hK
    rw [← sum_mul]
    congr 1
    -- (f) sum the weights
    have hdisj' : ((blocks H : Finset (Finset (Fin (n + 1)))) :
        Set (Finset (Fin (n + 1)))).PairwiseDisjoint fun B => K ∩ innerCuts B :=
      fun B hB B' hB' hne => disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right (hdisj hB hB' hne))
    have hU : (blocks H).biUnion (fun B => K ∩ innerCuts B) = K \ H := by
      rw [← inter_biUnion, biUnion_innerCuts_blocks]
      ext k
      simp
    have hE : ∀ E ∈ (K \ H).powerset, ∏ B ∈ blocks H, stepWeight ρ B (E ∩ innerCuts B) =
        ∏ B ∈ blocks H, stepWeight ρ B (E ∩ (K ∩ innerCuts B)) := by
      intro E hE
      rw [mem_powerset] at hE
      refine prod_congr rfl fun B _ => ?_
      rw [← inter_assoc, inter_eq_left.2 (hE.trans sdiff_subset)]
    rw [sum_congr rfl hE, ← hU, ← prod_sum_powerset_eq_sum_powerset_biUnion _ _ hdisj'
      (fun B F => stepWeight ρ B F)]
    refine prod_congr rfl fun B _ => ?_
    have h1 := sum_powerset_stepWeight_mul ρ B (K ∩ innerCuts B) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, ← sum_inter_add_sum_sdiff (innerCuts B) K ρ, inter_comm K]
    ring
  · intro E K
    simp only [mem_powerset, mem_filter, mem_univ, true_and, union_subset_iff, subset_sdiff]
    constructor
    · rintro ⟨⟨-, hEH⟩, hHK, hEK⟩
      exact ⟨⟨hEK, hEH⟩, hHK⟩
    · rintro ⟨⟨hEK, hEH⟩, hHK⟩
      exact ⟨⟨subset_univ _, hEH⟩, hHK, hEK⟩


/-- **Coefficients of the linearisation, for a subsystem.** For a set `B` of sites (a subsystem,
whose links are `innerCuts B`), crossover probabilities `ρ` and sets `G ⊆ K` of links,
`linCoeffIn ρ B G K = ∑_{G ⊆ H ⊆ K} (-1)^{|H \ G|} ∏_C (1 - ∑_{k ∈ I_C \ K} ρ_k)`, the product
running over the blocks `C` into which `H` cuts `B` and `I_C = innerCuts C`. For `B` all sites
this is `linCoeff ρ G K`. -/
def linCoeffIn (ρ : Fin n → ℝ) (B : Finset (Fin (n + 1))) (G K : Finset (Fin n)) : ℝ :=
  ∑ H ∈ K.powerset with G ⊆ H,
    (-1) ^ #(H \ G) * ∏ C ∈ blocksIn B H, (1 - ∑ k ∈ innerCuts C \ K, ρ k)

/-- **Coefficients of the linearisation.** For crossover probabilities `ρ` and sets `G`, `K` of
links, `z(G, K) = ∑_{G ⊆ H ⊆ K} (-1)^{|H \ G|} ∏_{C ∈ blocks H} (1 - ∑_{k ∈ I_C \ K} ρ_k)`
(`linCoeffIn` for all sites; `0` unless `G ⊆ K`). -/
def linCoeff (ρ : Fin n → ℝ) (G K : Finset (Fin n)) : ℝ :=
  linCoeffIn ρ univ G K

/-- **Eigenvalues.** For a set `G` of links, `λ_G = ∏_{B ∈ blocks G} (1 - ∑_{k ∈ innerCuts B} ρ_k)`,
the product over the blocks of `G` of one minus the total crossover probability of the links
inside the block: the source's product over the segments `I_i^G` of `G` (von Wangenheim, Baake
and Baake 2010, eq. (42)). -/
def eigenvalue (ρ : Fin n → ℝ) (G : Finset (Fin n)) : ℝ :=
  ∏ B ∈ blocks G, (1 - ∑ k ∈ innerCuts B, ρ k)

-- **Linearisation** (von Wangenheim, Baake and Baake 2010, Theorem 5): for a weight `p` of total
-- mass `1`, `T_G(Φ(p)) = ∑_{K ⊇ G} z(G, K) T_K(p)`.
theorem ldOperator_recombinationStep {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (ρ : Fin n → ℝ)
    (G : Finset (Fin n)) :
    ldOperator G (recombinationStep ρ p) = ∑ K with G ⊆ K, linCoeff ρ G K • ldOperator K p := by
  funext x
  rw [ldOperator, Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun H _ => by rw [recombinator_recombinationStep hp]]
  simp only [mul_sum]
  rw [sum_comm' (t' := univ.filter (G ⊆ ·)) (s' := fun K => K.powerset.filter (G ⊆ ·))]
  · refine sum_congr rfl fun K _ => ?_
    rw [linCoeff, linCoeffIn, sum_mul]
    refine sum_congr rfl fun H _ => ?_
    simp only [blocks]
    ring
  · intro H K
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    constructor
    · rintro ⟨hGH, hHK⟩
      exact ⟨⟨hHK, hGH⟩, hGH.trans hHK⟩
    · rintro ⟨⟨hHK, hGH⟩, -⟩
      exact ⟨hGH, hHK⟩

-- Reindexing the sets between `G` and `K` by their differences with `G`.
private theorem sum_filter_powerset_eq_sum_powerset_sdiff {M : Type*} [AddCommMonoid M]
    {G K : Finset (Fin n)} (hGK : G ⊆ K) (f : Finset (Fin n) → M) :
    ∑ H ∈ K.powerset with G ⊆ H, f H = ∑ E ∈ (K \ G).powerset, f (G ∪ E) := by
  refine sum_nbij' (fun H => H \ G) (fun E => G ∪ E) ?_ ?_ ?_ ?_ ?_
  · intro H hH
    simp only [mem_filter, mem_powerset] at hH
    simp only [mem_powerset]
    exact sdiff_subset_sdiff hH.1 le_rfl
  · intro E hE
    simp only [mem_powerset] at hE
    simp only [mem_filter, mem_powerset]
    exact ⟨union_subset hGK (hE.trans sdiff_subset), subset_union_left⟩
  · intro H hH
    simp only [mem_filter] at hH
    exact union_sdiff_of_subset hH.2
  · intro E hE
    simp only [mem_powerset] at hE
    rw [union_sdiff_left]
    exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hE disjoint_sdiff_self_left)
  · intro H hH
    simp only [mem_filter] at hH
    rw [union_sdiff_of_subset hH.2]

-- The alternating sum over the sets between `G` and `K`.
private theorem sum_filter_powerset_neg_one_pow (G K : Finset (Fin n)) :
    ∑ H ∈ K.powerset with G ⊆ H, (-1 : ℝ) ^ #(H \ G) = if G = K then 1 else 0 := by
  have hIcc : Icc G K = K.powerset.filter (G ⊆ ·) := by
    ext H
    simp [and_comm]
  rw [← hIcc, ← IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℝ) G K]
  refine sum_congr rfl fun H hH => ?_
  rw [mem_Icc] at hH
  rw [MathlibExt.Order.IncidenceAlgebra.MoebiusInversion.mu_finset_of_subset hH.1]

theorem linCoeff_empty_empty (ρ : Fin n → ℝ) :
    linCoeff ρ ∅ ∅ = 1 - ∑ k, ρ k := by
  rw [linCoeff, linCoeffIn, powerset_empty, filter_singleton, ite_eq_left (empty_subset _),
    sum_singleton, sdiff_self, bot_eq_empty, card_empty, pow_zero, one_mul, ← blocks, blocks_empty,
    prod_singleton, sdiff_empty]
  congr 2
  ext k
  simp [mem_innerCuts_univ]

-- The diagonal coefficients are the eigenvalues.
theorem linCoeff_self (ρ : Fin n → ℝ) (G : Finset (Fin n)) :
    linCoeff ρ G G = eigenvalue ρ G := by
  have hG : G.powerset.filter (G ⊆ ·) = {G} := by
    ext H
    simp only [mem_filter, mem_powerset, mem_singleton]
    exact ⟨fun h => subset_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  rw [linCoeff, linCoeffIn, hG, sum_singleton, sdiff_self, bot_eq_empty, card_empty, pow_zero,
    one_mul, eigenvalue, ← blocks]
  refine prod_congr rfl fun B hB => ?_
  rw [sdiff_eq_self_of_disjoint (disjoint_innerCuts hB).symm]

-- The coefficients into `T_L` vanish except `z(L, L) = 1` (von Wangenheim, Baake and Baake 2010,
-- Corollary 4).
theorem linCoeff_univ (ρ : Fin n → ℝ) (G : Finset (Fin n)) :
    linCoeff ρ G univ = if G = univ then 1 else 0 := by
  rw [linCoeff, linCoeffIn, ← sum_filter_powerset_neg_one_pow G univ]
  refine sum_congr rfl fun H _ => ?_
  rw [prod_eq_one fun C _ => by
    rw [sdiff_eq_empty_iff_subset.2 (subset_univ _), sum_empty, sub_zero], mul_one]

-- **Factorisation of the coefficients over the segments of `G`** (von Wangenheim, Baake and Baake
-- 2010, Theorem 5): for `G ⊆ K`, `z(G, K) = ∏_{B ∈ blocks G} z^{(B)}(∅, K ∩ I_B)`.
theorem linCoeff_eq_prod {ρ : Fin n → ℝ} {G K : Finset (Fin n)} (hGK : G ⊆ K) :
    linCoeff ρ G K = ∏ B ∈ blocks G, linCoeffIn ρ B ∅ (K ∩ innerCuts B) := by
  have hdisj : ((blocks G : Finset (Finset (Fin (n + 1)))) :
      Set (Finset (Fin (n + 1)))).PairwiseDisjoint fun B => K ∩ innerCuts B :=
    fun B hB B' hB' hne => disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (disjoint_innerCuts_of_mem_blocksIn hB hB' hne))
  have hU : (blocks G).biUnion (fun B => K ∩ innerCuts B) = K \ G := by
    rw [← inter_biUnion, biUnion_innerCuts_blocks]
    ext k
    simp
  simp only [linCoeffIn]
  rw [linCoeff, linCoeffIn, sum_filter_powerset_eq_sum_powerset_sdiff hGK]
  simp only [empty_subset, filter_true_of_mem, sdiff_empty, implies_true]
  rw [prod_sum_powerset_eq_sum_powerset_biUnion _ _ hdisj
    (fun B F => (-1) ^ #F * ∏ C ∈ blocksIn B F, (1 - ∑ k ∈ innerCuts C \ (K ∩ innerCuts B), ρ k)),
    hU]
  refine sum_congr rfl fun E hE => ?_
  rw [mem_powerset] at hE
  have hEG : Disjoint G E := disjoint_of_subset_right hE disjoint_sdiff
  have hcard : #E = ∑ B ∈ blocks G, #(E ∩ (K ∩ innerCuts B)) := by
    have hEU : E = (blocks G).biUnion fun B => E ∩ (K ∩ innerCuts B) := by
      rw [← inter_biUnion, hU, inter_eq_left.2 hE]
    conv_lhs => rw [hEU]
    rw [card_biUnion]
    intro B hB B' hB' hne
    exact disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (hdisj hB hB' hne))
  rw [union_sdiff_left, sdiff_eq_self_of_disjoint hEG.symm, hcard, ← prod_pow_eq_pow_sum,
    ← blocks, prod_blocks_eq_prod_prod (subset_union_left : G ⊆ G ∪ E), ← prod_mul_distrib]
  refine prod_congr rfl fun B hB => ?_
  have hEB : E ∩ (K ∩ innerCuts B) = E ∩ innerCuts B := by
    rw [← inter_assoc, inter_eq_left.2 (hE.trans sdiff_subset)]
  rw [hEB, blocksIn_eq_blocksIn_inter hB (G ∪ E), union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.1 (disjoint_innerCuts hB), empty_union]
  congr 1
  refine prod_congr rfl fun C hC => ?_
  have hCB : innerCuts C ⊆ innerCuts B :=
    (innerCuts_subset_of_mem_blocksIn hC).trans sdiff_subset
  congr 2
  ext k
  simp only [mem_sdiff, mem_inter]
  constructor
  · rintro ⟨hk, hkK⟩
    exact ⟨hk, fun h => hkK h.1⟩
  · rintro ⟨hk, hkK⟩
    exact ⟨hk, fun h => hkK ⟨h, hCB hk⟩⟩


/-! ### Eigenvalues -/

-- The block of `G` containing the two endpoints of a link `β ∉ G`.
theorem exists_mem_blocks_mem_innerCuts {G : Finset (Fin n)} {β : Fin n} (hβ : β ∉ G) :
    ∃ B ∈ blocks G, β ∈ innerCuts B := by
  have h : β ∈ (blocks G).biUnion innerCuts := by
    rw [biUnion_innerCuts_blocks]
    simp [hβ]
  simpa using h

-- For `ρ_k ≥ 0` at every link and `∑_k ρ_k ≤ 1`, every eigenvalue `λ_G` lies in `[0, 1]`.
theorem eigenvalue_nonneg {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    (G : Finset (Fin n)) : 0 ≤ eigenvalue ρ G :=
  prod_nonneg fun _ _ => sub_nonneg.2 ((sum_le_univ_sum_of_nonneg hρ).trans hρ1)

theorem eigenvalue_le_one {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    (G : Finset (Fin n)) : eigenvalue ρ G ≤ 1 :=
  prod_le_one₀ (fun _ _ => sub_nonneg.2 ((sum_le_univ_sum_of_nonneg hρ).trans hρ1))
    fun _ _ => sub_le_self _ (sum_nonneg fun k _ => hρ k)

-- For `ρ_k > 0` at every link and `∑_k ρ_k ≤ 1`, adding one link to `G` strictly increases the
-- eigenvalue (the step of the source's proof of Lemma 5).
theorem eigenvalue_lt_eigenvalue_insert {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρ1 : ∑ k, ρ k ≤ 1) {G : Finset (Fin n)} {β : Fin n} (hβ : β ∉ G) :
    eigenvalue ρ G < eigenvalue ρ (insert β G) := by
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => (hρ k).le
  obtain ⟨B₀, hB₀, hβB₀⟩ := exists_mem_blocks_mem_innerCuts hβ
  have hfac : ∀ B ∈ blocks G, ∏ C ∈ blocksIn B (insert β G), (1 - ∑ k ∈ innerCuts C, ρ k) =
      if β ∈ innerCuts B then
        (1 - ∑ k ∈ innerCuts (lowerPart β B), ρ k) * (1 - ∑ k ∈ innerCuts (upperPart β B), ρ k)
      else 1 - ∑ k ∈ innerCuts B, ρ k := by
    intro B hB
    have h1 : blocksIn B (insert β G) = blocksIn B {β} := by
      rw [blocksIn_eq_blocksIn_inter hB, blocksIn_eq_blocksIn_inter hB {β}, insert_eq,
        union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 (disjoint_innerCuts hB),
        union_empty]
    rw [h1]
    split_ifs with h
    · rw [blocksIn_singleton h, prod_pair (lowerPart_ne_upperPart h)]
    · rw [blocksIn_singleton_of_notMem hB h, prod_singleton]
  rw [eigenvalue, eigenvalue, prod_blocks_eq_prod_prod (subset_insert β G), prod_congr rfl hfac,
    ← mul_prod_erase _ _ hB₀, ← mul_prod_erase _ _ hB₀, ite_eq_left hβB₀]
  have hrest : ∏ B ∈ (blocks G).erase B₀,
      (if β ∈ innerCuts B then (1 - ∑ k ∈ innerCuts (lowerPart β B), ρ k) *
        (1 - ∑ k ∈ innerCuts (upperPart β B), ρ k) else 1 - ∑ k ∈ innerCuts B, ρ k) =
      ∏ B ∈ (blocks G).erase B₀, (1 - ∑ k ∈ innerCuts B, ρ k) := by
    refine prod_congr rfl fun B hB => ?_
    rw [mem_erase] at hB
    rw [ite_eq_right fun h => disjoint_left.1
      (disjoint_innerCuts_of_mem_blocksIn hB.2 hB₀ hB.1) h hβB₀]
  rw [hrest]
  have hpos : 0 < ∏ B ∈ (blocks G).erase B₀, (1 - ∑ k ∈ innerCuts B, ρ k) := by
    refine prod_pos fun B hB => ?_
    rw [mem_erase] at hB
    have hsub : innerCuts B ⊆ univ.erase β := fun k hk => mem_erase.2
      ⟨fun h => disjoint_left.1 (disjoint_innerCuts_of_mem_blocksIn hB.2 hB₀ hB.1) hk
        (h ▸ hβB₀), mem_univ k⟩
    have h1 : ∑ k ∈ innerCuts B, ρ k ≤ ∑ k ∈ univ.erase β, ρ k :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hρ0 k
    have h2 := sum_erase_add univ ρ (mem_univ β)
    linarith [hρ β]
  refine mul_lt_mul_of_pos_right ?_ hpos
  rw [sum_innerCuts_split hβB₀]
  have ha := sum_nonneg fun k (_ : k ∈ innerCuts (lowerPart β B₀)) => hρ0 k
  have hb := sum_nonneg fun k (_ : k ∈ innerCuts (upperPart β B₀)) => hρ0 k
  nlinarith [hρ β, mul_nonneg ha hb]

-- **Strict ordering of the eigenvalues** (von Wangenheim, Baake and Baake 2010, Lemma 5): for `ρ_α
-- > 0` at every link and `∑ ρ_α ≤ 1`, `λ_G < λ_H` whenever `G ⊊ H`.
theorem eigenvalue_lt_eigenvalue {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {G H : Finset (Fin n)} (hGH : G ⊂ H) : eigenvalue ρ G < eigenvalue ρ H := by
  have key : ∀ d : ℕ, ∀ G H : Finset (Fin n), G ⊂ H → #(H \ G) = d →
      eigenvalue ρ G < eigenvalue ρ H := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro G H hGH hd
      obtain ⟨β, hβH, hβG⟩ := exists_of_ssubset hGH
      have h1 := eigenvalue_lt_eigenvalue_insert hρ hρ1 hβG
      by_cases heq : insert β G = H
      · rwa [← heq]
      · have hsub : insert β G ⊂ H := ssubset_of_subset_of_ne (insert_subset hβH hGH.subset) heq
        have hlt : #(H \ insert β G) < d := by
          rw [← hd]
          refine card_lt_card ⟨sdiff_subset_sdiff le_rfl (subset_insert β G), fun h => ?_⟩
          have := h (mem_sdiff.2 ⟨hβH, hβG⟩)
          simp at this
        exact h1.trans (ih _ hlt _ _ hsub rfl)
  exact key _ G H hGH rfl

theorem eigenvalue_univ (ρ : Fin n → ℝ) : eigenvalue ρ univ = 1 := by
  rw [eigenvalue, blocks_univ, prod_image (fun i _ j _ h => singleton_injective h)]
  refine prod_eq_one fun i _ => ?_
  have : innerCuts ({i} : Finset (Fin (n + 1))) = ∅ := by
    ext k
    simp only [innerCuts, mem_filter, mem_univ, true_and, mem_singleton, notMem_empty,
      iff_false, not_and]
    intro h1 h2
    have := congrArg Fin.val (h1.trans h2.symm)
    simp at this
  rw [this, sum_empty, sub_zero]

theorem eigenvalue_lt_one {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {H : Finset (Fin n)} (hH : H ≠ univ) : eigenvalue ρ H < 1 := by
  obtain ⟨β, hβ⟩ : ∃ β, β ∉ H := by
    by_contra h
    exact hH (eq_univ_of_forall fun β => not_not.1 fun hβ => h ⟨β, hβ⟩)
  exact (eigenvalue_lt_eigenvalue_insert hρ hρ1 hβ).trans_le
    (eigenvalue_le_one (fun k => (hρ k).le) hρ1 _)


/-- **Law of one single-crossover event.** For crossover probabilities `ρ k ≥ 0` with
`∑_k ρ k ≤ 1`, this is a probability law on `Option (Fin n)` (`crossoverLaw_nonneg`,
`sum_crossoverLaw`): in one generation, the crossover falls at link `k` with probability `ρ k`,
and there is no crossover (`none`) with probability `1 - ∑_k ρ k`. -/
def crossoverLaw (ρ : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1 - ∑ k, ρ k
  | some k => ρ k

/-- **Avoiding a set of links.** A single-crossover event `o` avoids a set `I` of links when it
is no crossover, or a crossover at a link outside `I`. -/
def Avoids (I : Finset (Fin n)) : Option (Fin n) → Prop
  | none => True
  | some k => k ∉ I

instance (I : Finset (Fin n)) (o : Option (Fin n)) : Decidable (Avoids I o) := by
  cases o <;> unfold Avoids <;> infer_instance

-- For `ρ k ≥ 0` with `∑_k ρ k ≤ 1`, the weights of `crossoverLaw ρ` are nonnegative.
theorem crossoverLaw_nonneg {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    (o : Option (Fin n)) : 0 ≤ crossoverLaw ρ o := by
  cases o with
  | none => exact sub_nonneg.2 hρ1
  | some k => exact hρ k

-- The weights of `crossoverLaw ρ` sum to `1`.
theorem sum_crossoverLaw (ρ : Fin n → ℝ) : ∑ o, crossoverLaw ρ o = 1 := by
  rw [Fintype.sum_option]
  simp only [crossoverLaw]
  ring

-- The probability that one single-crossover event avoids the links `I` is `1 - ∑_{k ∈ I} ρ_k`.
theorem sum_crossoverLaw_avoids (ρ : Fin n → ℝ) (I : Finset (Fin n)) :
    ∑ o, (if Avoids I o then crossoverLaw ρ o else 0) = 1 - ∑ k ∈ I, ρ k := by
  rw [Fintype.sum_option]
  simp only [Avoids, ite_true, crossoverLaw]
  rw [← sum_filter, ← sum_filter_add_sum_filter_not univ (fun k => k ∈ I) ρ]
  simp only [filter_mem_eq_inter, univ_inter]
  ring

-- `λ_G` is the probability that independent single-crossover events, one in each block of `G`,
-- all avoid the links inside their blocks: no further crossover inside any segment of `G`.
theorem eigenvalue_eq_sum (ρ : Fin n → ℝ) (G : Finset (Fin n)) :
    eigenvalue ρ G = ∑ ω : blocks G → Option (Fin n),
      ∏ B, (if Avoids (innerCuts B.1) (ω B) then crossoverLaw ρ (ω B) else 0) := by
  rw [← Fintype.prod_sum (fun (B : blocks G) o =>
    if Avoids (innerCuts B.1) o then crossoverLaw ρ o else 0)]
  simp only [sum_crossoverLaw_avoids, eigenvalue]
  exact (prod_coe_sort (blocks G) fun B => 1 - ∑ k ∈ innerCuts B, ρ k).symm

/-! ### Diagonalisation -/

/-- **Coefficients of the diagonalising transformation** (von Wangenheim, Baake and Baake 2010,
Theorem 6). For crossover probabilities `ρ` and sets `G ⊆ H` of links, `c(G, G) = 1` and, for
`H ⊋ G`, `c(G, H) = (∑_{H ⊋ K ⊇ G} c(G, K) z(K, H)) / (λ_G - λ_H)`, by recursion on `|H|`;
`c(G, H) = 0` unless `G ⊆ H`. The quotient uses Lean's convention `x / 0 = 0`; when every
`ρ_k > 0` and `∑_k ρ_k ≤ 1`, the denominators `λ_G - λ_H` are nonzero
(`eigenvalue_lt_eigenvalue`). -/
noncomputable def eigenCoeff (ρ : Fin n → ℝ) (G H : Finset (Fin n)) : ℝ :=
  if H = G then 1
  else if G ⊆ H then
    (∑ K ∈ (H.powerset.filter fun K => G ⊆ K ∧ K ≠ H).attach,
        eigenCoeff ρ G K.1 * linCoeff ρ K.1 H) / (eigenvalue ρ G - eigenvalue ρ H)
  else 0
termination_by #H
decreasing_by
  have hK := K.2
  simp only [mem_filter, mem_powerset] at hK
  exact card_lt_card (ssubset_of_subset_of_ne hK.1 hK.2.2)

/-- **Coefficients of the inverse transformation** (von Wangenheim, Baake and Baake 2010,
Theorem 6). For sets `G ⊆ K` of links, `c*(G, G) = 1` and, for `K ⊋ G`,
`c*(G, K) = -∑_{K ⊋ H ⊇ G} c*(G, H) c(H, K)`, by recursion on `|K|`; `c*(G, K) = 0` unless
`G ⊆ K`. -/
noncomputable def invCoeff (ρ : Fin n → ℝ) (G K : Finset (Fin n)) : ℝ :=
  if K = G then 1
  else if G ⊆ K then
    -∑ H ∈ (K.powerset.filter fun H => G ⊆ H ∧ H ≠ K).attach,
        invCoeff ρ G H.1 * eigenCoeff ρ H.1 K
  else 0
termination_by #K
decreasing_by
  have hH := H.2
  simp only [mem_filter, mem_powerset] at hH
  exact card_lt_card (ssubset_of_subset_of_ne hH.1 hH.2.2)

/-- **Diagonalising operators.** `U_G = ∑_{H ⊇ G} c(G, H) T_H` (von Wangenheim, Baake and Baake
2010, eq. (39)). -/
noncomputable def eigenOperator (ρ : Fin n → ℝ) (G : Finset (Fin n)) (p : (∀ i, X i) → ℝ) :
    (∀ i, X i) → ℝ :=
  ∑ H with G ⊆ H, eigenCoeff ρ G H • ldOperator H p

theorem eigenCoeff_self (ρ : Fin n → ℝ) (G : Finset (Fin n)) : eigenCoeff ρ G G = 1 := by
  rw [eigenCoeff, ite_eq_left rfl]

theorem eigenCoeff_of_ssubset (ρ : Fin n → ℝ) {G H : Finset (Fin n)} (hGH : G ⊂ H) :
    eigenCoeff ρ G H = (∑ K ∈ H.powerset with G ⊆ K ∧ K ≠ H,
      eigenCoeff ρ G K * linCoeff ρ K H) / (eigenvalue ρ G - eigenvalue ρ H) := by
  rw [eigenCoeff, ite_eq_right hGH.ne', ite_eq_left hGH.subset]
  congr 1
  exact sum_attach _ (fun K => eigenCoeff ρ G K * linCoeff ρ K H)

theorem invCoeff_self (ρ : Fin n → ℝ) (G : Finset (Fin n)) : invCoeff ρ G G = 1 := by
  rw [invCoeff, ite_eq_left rfl]

theorem invCoeff_of_ssubset (ρ : Fin n → ℝ) {G K : Finset (Fin n)} (hGK : G ⊂ K) :
    invCoeff ρ G K = -∑ H ∈ K.powerset with G ⊆ H ∧ H ≠ K,
      invCoeff ρ G H * eigenCoeff ρ H K := by
  rw [invCoeff, ite_eq_right hGK.ne', ite_eq_left hGK.subset]
  congr 1
  exact sum_attach _ (fun H => invCoeff ρ G H * eigenCoeff ρ H K)

-- Splitting off the top term of a sum over the sets between `G` and `K`.
private theorem sum_filter_powerset_eq_add {M : Type*} [AddCommMonoid M] {G K : Finset (Fin n)}
    (hGK : G ⊆ K) (f : Finset (Fin n) → M) :
    ∑ H ∈ K.powerset with G ⊆ H, f H = f K + ∑ H ∈ K.powerset with G ⊆ H ∧ H ≠ K, f H := by
  rw [← sum_filter_add_sum_filter_not (K.powerset.filter (G ⊆ ·)) (· = K), filter_filter,
    filter_filter]
  congr 1
  rw [show K.powerset.filter (fun H => G ⊆ H ∧ H = K) = {K} by
    ext H
    simp only [mem_filter, mem_powerset, mem_singleton]
    exact ⟨fun h => h.2.2, fun h => by subst h; exact ⟨le_rfl, hGK, rfl⟩⟩, sum_singleton]

-- Exchanging a sum over `H ⊇ G` and a sum over `K ⊇ H`.
private theorem sum_filter_sum_filter_comm {M : Type*} [AddCommMonoid M] (G : Finset (Fin n))
    (f : Finset (Fin n) → Finset (Fin n) → M) :
    ∑ H with G ⊆ H, ∑ K with H ⊆ K, f H K = ∑ K with G ⊆ K, ∑ H ∈ K.powerset with G ⊆ H, f H K := by
  refine sum_comm' fun H K => ?_
  simp only [mem_filter, mem_univ, true_and, mem_powerset]
  exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.1.trans h.2⟩, fun h => ⟨h.1.2, h.1.1⟩⟩

-- **Diagonalisation** (von Wangenheim, Baake and Baake 2010, eq. (40) and Theorem 6): for `ρ_α >
-- 0` at every link, `∑ ρ_α ≤ 1` and a weight `p` of total mass `1`, `U_G(Φ(p)) = λ_G U_G(p)`.
theorem eigenOperator_recombinationStep {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (G : Finset (Fin n)) :
    eigenOperator ρ G (recombinationStep ρ p) = eigenvalue ρ G • eigenOperator ρ G p := by
  simp only [eigenOperator, ldOperator_recombinationStep hp, smul_sum, smul_smul]
  rw [sum_filter_sum_filter_comm G
    (fun H K => (eigenCoeff ρ G H * linCoeff ρ H K) • ldOperator K p)]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_filter] at hK
  rw [← sum_smul]
  congr 1
  rw [sum_filter_powerset_eq_add hK.2, linCoeff_self]
  by_cases hKG : K = G
  · subst hKG
    rw [show K.powerset.filter (fun H => K ⊆ H ∧ H ≠ K) = ∅ by
      ext H
      simp only [mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
      exact fun h1 h2 => (subset_antisymm h1 h2).symm ▸ fun h => h rfl
    , sum_empty, add_zero, eigenCoeff_self, one_mul, mul_one]
  · have hGK : G ⊂ K := ssubset_of_subset_of_ne hK.2 (Ne.symm hKG)
    have hne : eigenvalue ρ G - eigenvalue ρ K ≠ 0 :=
      sub_ne_zero.2 (eigenvalue_lt_eigenvalue hρ hρ1 hGK).ne
    have hrec := eigenCoeff_of_ssubset ρ hGK
    rw [eq_div_iff hne] at hrec
    rw [← hrec]
    ring

-- **The inverse transformation** (von Wangenheim, Baake and Baake 2010, eq. (44)): `T_G = ∑_{H ⊇
-- G} c*(G, H) U_H`.
theorem ldOperator_eq_sum_invCoeff (ρ : Fin n → ℝ) (G : Finset (Fin n)) (p : (∀ i, X i) → ℝ) :
    ldOperator G p = ∑ H with G ⊆ H, invCoeff ρ G H • eigenOperator ρ H p := by
  simp only [eigenOperator, smul_sum, smul_smul]
  rw [sum_filter_sum_filter_comm G
    (fun H K => (invCoeff ρ G H * eigenCoeff ρ H K) • ldOperator K p)]
  rw [sum_eq_single_of_mem G (by simp)]
  · rw [← sum_smul]
    have h : (G.powerset.filter fun H => G ⊆ H) = {G} := by
      ext H
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun h => subset_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
    rw [h, sum_singleton, invCoeff_self, eigenCoeff_self, one_mul, one_smul]
  · intro K hK hKG
    rw [mem_filter] at hK
    have hGK : G ⊂ K := ssubset_of_subset_of_ne hK.2 (Ne.symm hKG)
    rw [← sum_smul, sum_filter_powerset_eq_add hK.2, eigenCoeff_self, mul_one,
      invCoeff_of_ssubset ρ hGK, neg_add_cancel, zero_smul]


/-! ### The solution and its limit -/

/-- **Coefficient functions of the solution** (von Wangenheim, Baake and Baake 2010, Theorem 8):
`a_G(t) = ∑_{M ⊆ G} (-1)^{|G \ M|} ∑_{H ⊆ M} ∑_{K ⊆ H} c(H, M) λ_H^t c*(K, H)`. -/
noncomputable def solutionCoeff (ρ : Fin n → ℝ) (G : Finset (Fin n)) (t : ℕ) : ℝ :=
  ∑ M ∈ G.powerset, (-1) ^ #(G \ M) *
    ∑ H ∈ M.powerset, ∑ K ∈ H.powerset, eigenCoeff ρ H M * eigenvalue ρ H ^ t * invCoeff ρ K H

theorem iterate_nonneg {ρ : Fin n → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {p : (∀ i, X i) → ℝ} (hp : ∀ y, 0 ≤ p y) (t : ℕ) (x : ∀ i, X i) :
    0 ≤ (recombinationStep ρ)^[t] p x := by
  induction t generalizing x with
  | zero => exact hp x
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact recombinationStep_nonneg hρ hρ1 ih x

theorem sum_iterate (ρ : Fin n → ℝ) {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (t : ℕ) :
    ∑ x, (recombinationStep ρ)^[t] p x = 1 := by
  induction t with
  | zero => exact hp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact sum_recombinationStep ρ ih

theorem eigenOperator_iterate {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (H : Finset (Fin n)) (t : ℕ) :
    eigenOperator ρ H ((recombinationStep ρ)^[t] p) = eigenvalue ρ H ^ t • eigenOperator ρ H p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', eigenOperator_recombinationStep hρ hρ1 (sum_iterate ρ hp t),
      ih, smul_smul, pow_succ, mul_comm]

-- Exchanging a sum over all `K` and `H ⊇ K`.
private theorem sum_sum_filter_comm {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin n) → Finset (Fin n) → M) :
    ∑ K, ∑ H with K ⊆ H, f K H = ∑ H, ∑ K ∈ H.powerset, f K H := by
  refine sum_comm' fun K H => ?_
  simp only [mem_filter, mem_univ, true_and, mem_powerset, and_true]

-- The solution in terms of the diagonalising operators: for `ρ_k > 0` at every link,
-- `∑_k ρ_k ≤ 1` and a weight `p` of total mass `1`,
-- `Φ^t(p) = ∑_H (∑_{K ⊆ H} c*(K, H)) λ_H^t U_H(p)`.
theorem iterate_eq_sum_eigenOperator {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (t : ℕ) :
    (recombinationStep ρ)^[t] p =
      ∑ H, ((∑ K ∈ H.powerset, invCoeff ρ K H) * eigenvalue ρ H ^ t) • eigenOperator ρ H p := by
  funext x
  have h1 : (recombinationStep ρ)^[t] p x = ∑ K, ldOperator K ((recombinationStep ρ)^[t] p) x := by
    conv_lhs => rw [← recombinator_empty ((recombinationStep ρ)^[t] p)]
    rw [recombinator_eq_sum_ldOperator]
    simp
  rw [h1]
  simp only [ldOperator_eq_sum_invCoeff ρ _ ((recombinationStep ρ)^[t] p),
    eigenOperator_iterate hρ hρ1 hp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_sum_filter_comm
    (fun K H => invCoeff ρ K H * (eigenvalue ρ H ^ t * eigenOperator ρ H p x))]
  refine sum_congr rfl fun H _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun K _ => ?_
  ring

-- **The solution** (von Wangenheim, Baake and Baake 2010, eq. (46) and Theorem 8): for `ρ_α > 0`
-- at every link, `∑ ρ_α ≤ 1` and a weight `p` of total mass `1`, `Φ^t(p) = ∑_G a_G(t) R_G(p)`.
theorem iterate_eq_sum_solutionCoeff {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) (t : ℕ) :
    (recombinationStep ρ)^[t] p = ∑ G, solutionCoeff ρ G t • recombinator G p := by
  rw [iterate_eq_sum_eigenOperator hρ hρ1 hp]
  funext x
  simp only [eigenOperator, ldOperator, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  -- exchange `H ⊆ M`, then `M ⊆ N`
  rw [sum_sum_filter_comm]
  conv_lhs => arg 2; ext M; rw [sum_comm]
  rw [sum_sum_filter_comm]
  refine sum_congr rfl fun N _ => ?_
  rw [solutionCoeff, sum_mul]
  refine sum_congr rfl fun M _ => ?_
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun H _ => sum_congr rfl fun K _ => ?_
  ring


theorem eigenCoeff_univ (ρ : Fin n → ℝ) {G : Finset (Fin n)} (hG : G ≠ univ) :
    eigenCoeff ρ G univ = 0 := by
  rw [eigenCoeff_of_ssubset ρ (ssubset_of_subset_of_ne (subset_univ G) hG)]
  rw [sum_eq_zero fun K hK => by
    rw [mem_filter] at hK
    rw [linCoeff_univ, ite_eq_right hK.2.2, mul_zero], zero_div]

theorem invCoeff_univ (ρ : Fin n → ℝ) {G : Finset (Fin n)} (hG : G ≠ univ) :
    invCoeff ρ G univ = 0 := by
  rw [invCoeff_of_ssubset ρ (ssubset_of_subset_of_ne (subset_univ G) hG)]
  rw [sum_eq_zero fun H hH => by
    rw [mem_filter] at hH
    rw [eigenCoeff_univ ρ hH.2.2, mul_zero], neg_zero]

theorem eigenOperator_univ (ρ : Fin n → ℝ) (p : (∀ i, X i) → ℝ) :
    eigenOperator ρ univ p = recombinator univ p := by
  have h : (univ : Finset (Finset (Fin n))).filter (fun H => (univ : Finset (Fin n)) ⊆ H) =
      {univ} := by
    ext H
    simp only [mem_filter, mem_univ, true_and, mem_singleton, univ_subset_iff]
  rw [eigenOperator, h, sum_singleton, eigenCoeff_self, one_smul, ldOperator, h, sum_singleton,
    sdiff_self, bot_eq_empty, card_empty, pow_zero, one_smul]

-- **Convergence to linkage equilibrium** (von Wangenheim, Baake and Baake 2010, Proposition 7): for
-- `ρ_α > 0` at every link, `∑ ρ_α ≤ 1` and a probability distribution `p`, the iterates `Φ^t(p)`
-- converge to `R_L(p)` exponentially fast in the variation norm.
theorem exists_sum_abs_iterate_sub_le {ρ : Fin n → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k ≤ 1)
    {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1) :
    ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ t : ℕ,
      ∑ x, |(recombinationStep ρ)^[t] p x - recombinator univ p x| ≤ C * r ^ t := by
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => (hρ k).le
  set S := (univ : Finset (Finset (Fin n))).filter fun H => H ≠ univ with hS
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ H ∈ S, eigenvalue ρ H ≤ r := by
    rcases S.eq_empty_or_nonempty with hS' | hS'
    · exact ⟨0, le_rfl, zero_lt_one, by simp [hS']⟩
    · obtain ⟨H₀, hH₀, hmax⟩ := S.exists_max_image (eigenvalue ρ) hS'
      exact ⟨eigenvalue ρ H₀, eigenvalue_nonneg hρ0 hρ1 H₀,
        eigenvalue_lt_one hρ hρ1 (mem_filter.1 hH₀).2, hmax⟩
  have ha_univ : ∑ K ∈ (univ : Finset (Fin n)).powerset, invCoeff ρ K univ = 1 := by
    rw [powerset_univ, ← sum_filter_add_sum_filter_not univ (fun K => K = univ),
      filter_eq' univ univ, ite_eq_left (mem_univ _), sum_singleton, invCoeff_self,
      sum_eq_zero fun K hK => invCoeff_univ ρ (mem_filter.1 hK).2, add_zero]
  refine ⟨∑ x, ∑ H ∈ S, |∑ K ∈ H.powerset, invCoeff ρ K H| * |eigenOperator ρ H p x|, r, hr0,
    hr1, fun t => ?_⟩
  have hdecomp : ∀ x, (recombinationStep ρ)^[t] p x - recombinator univ p x =
      ∑ H ∈ S, (∑ K ∈ H.powerset, invCoeff ρ K H) * eigenvalue ρ H ^ t * eigenOperator ρ H p x := by
    intro x
    rw [iterate_eq_sum_eigenOperator hρ hρ1 hp, Finset.sum_apply,
      ← sum_filter_add_sum_filter_not univ (fun H => H ≠ univ)]
    have h1 : (univ : Finset (Finset (Fin n))).filter (fun H => ¬ H ≠ univ) = {univ} := by
      ext H
      simp
    rw [h1, sum_singleton, Pi.smul_apply, smul_eq_mul, eigenOperator_univ, eigenvalue_univ,
      one_pow, mul_one, ha_univ, one_mul, add_sub_cancel_right, hS]
    refine sum_congr rfl fun H _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [hdecomp, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H hH => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (eigenvalue_nonneg hρ0 hρ1 H)]
  have h1 := pow_le_pow_left₀ (eigenvalue_nonneg hρ0 hρ1 H) (hr H hH) t
  have h2 := mul_nonneg (abs_nonneg (∑ K ∈ H.powerset, invCoeff ρ K H))
    (abs_nonneg (eigenOperator ρ H p x))
  nlinarith

/-! ### Linkage-disequilibrium operators that are already diagonal -/

-- For a nonempty set `K'` of links inside a block `B` of `G` with at most two inner links,
-- `z^{(B)}(∅, K') = 0`.
theorem linCoeffIn_eq_zero {ρ : Fin n → ℝ} {G : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks G) (hcard : #(innerCuts B) ≤ 2) {K' : Finset (Fin n)}
    (hK' : K' ⊆ innerCuts B) (hne : K'.Nonempty) : linCoeffIn ρ B ∅ K' = 0 := by
  by_cases hall : innerCuts B ⊆ K'
  · rw [linCoeffIn]
    have h : ∀ F ∈ K'.powerset.filter (fun F => ∅ ⊆ F), (-1 : ℝ) ^ #(F \ ∅) *
        ∏ C ∈ blocksIn B F, (1 - ∑ k ∈ innerCuts C \ K', ρ k) = (-1) ^ #(F \ ∅) := by
      intro F _
      rw [prod_eq_one fun C hC => ?_, mul_one]
      rw [sdiff_eq_empty_iff_subset.2 (((innerCuts_subset_of_mem_blocksIn hC).trans
        sdiff_subset).trans hall), sum_empty, sub_zero]
    rw [sum_congr rfl h, sum_filter_powerset_neg_one_pow, ite_eq_right]
    exact fun h => hne.ne_empty h.symm
  · obtain ⟨γ, hγB, hγK⟩ := not_subset.1 hall
    obtain ⟨β, hβ⟩ := hne
    have hK'β : K' = {β} := by
      have hsub : K' ⊆ (innerCuts B).erase γ := fun k hk =>
        mem_erase.2 ⟨fun h => hγK (h ▸ hk), hK' hk⟩
      have hle : #K' ≤ 1 := by
        have := card_le_card hsub
        rw [card_erase_of_mem hγB] at this
        omega
      exact eq_singleton_iff_unique_mem.2 ⟨hβ, fun k hk => card_le_one.1 hle k hk β hβ⟩
    subst hK'β
    have hβB : β ∈ innerCuts B := hK' (mem_singleton_self β)
    have hps : ({β} : Finset (Fin n)).powerset = {∅, {β}} := by
      ext F
      simp [subset_singleton_iff]
    rw [linCoeffIn, filter_true_of_mem fun F _ => empty_subset F, hps,
      sum_insert (by simp), sum_singleton, sdiff_empty, sdiff_empty, card_empty, card_singleton,
      blocksIn_empty (nonempty_of_mem_blocksIn hB), prod_singleton, blocksIn_singleton hβB,
      prod_pair (lowerPart_ne_upperPart hβB)]
    have hlow : innerCuts (lowerPart β B) \ {β} = innerCuts (lowerPart β B) :=
      sdiff_eq_self_of_disjoint (disjoint_singleton_right.2 (by rw [innerCuts_lowerPart]; simp))
    have hupp : innerCuts (upperPart β B) \ {β} = innerCuts (upperPart β B) :=
      sdiff_eq_self_of_disjoint (disjoint_singleton_right.2 (by rw [innerCuts_upperPart]; simp))
    have hmid : ∑ k ∈ innerCuts B \ {β}, ρ k =
        ∑ k ∈ innerCuts (lowerPart β B), ρ k + ∑ k ∈ innerCuts (upperPart β B), ρ k := by
      have h1 := sum_innerCuts_split hβB ρ
      have h2 := sum_sdiff (f := ρ) (singleton_subset_iff.2 hβB)
      rw [sum_singleton] at h2
      linarith
    have hzero : (∑ k ∈ innerCuts (lowerPart β B), ρ k) *
        (∑ k ∈ innerCuts (upperPart β B), ρ k) = 0 := by
      have hc := sum_innerCuts_split hβB (fun _ => (1 : ℕ))
      simp only [sum_const, smul_eq_mul, mul_one] at hc
      rcases Nat.eq_zero_or_pos #(innerCuts (lowerPart β B)) with h0 | h0
      · rw [card_eq_zero.1 h0, sum_empty, zero_mul]
      · have : #(innerCuts (upperPart β B)) = 0 := by omega
        rw [card_eq_zero.1 this, sum_empty, mul_zero]
    rw [hlow, hupp, hmid]
    linear_combination -hzero

-- For `G` whose segments contain at most two links each, `z(G, K) = 0` for `K ⊋ G` (von Wangenheim,
-- Baake and Baake 2010, eq. (38)).
theorem linCoeff_eq_zero_of_card_innerCuts_le_two {ρ : Fin n → ℝ} {G K : Finset (Fin n)}
    (hG : ∀ B ∈ blocks G, #(innerCuts B) ≤ 2) (hGK : G ⊂ K) : linCoeff ρ G K = 0 := by
  rw [linCoeff_eq_prod hGK.subset]
  obtain ⟨β, hβK, hβG⟩ := exists_of_ssubset hGK
  obtain ⟨B₀, hB₀, hβB₀⟩ := exists_mem_blocks_mem_innerCuts hβG
  exact prod_eq_zero hB₀ (linCoeffIn_eq_zero hB₀ (hG B₀ hB₀) inter_subset_right
    ⟨β, mem_inter.2 ⟨hβK, hβB₀⟩⟩)

-- **Linkage-disequilibrium operators that are eigenvectors** (von Wangenheim, Baake and Baake 2010,
-- Theorem 7): if every segment of `G` contains at most two links, then `T_G(Φ(p)) = λ_G T_G(p)` for
-- every weight `p` of total mass `1`.
theorem ldOperator_recombinationStep_of_card_le_two {p : (∀ i, X i) → ℝ} (hp : ∑ y, p y = 1)
    (ρ : Fin n → ℝ) {G : Finset (Fin n)} (hG : ∀ B ∈ blocks G, #(innerCuts B) ≤ 2) :
    ldOperator G (recombinationStep ρ p) = eigenvalue ρ G • ldOperator G p := by
  rw [ldOperator_recombinationStep hp, sum_eq_single_of_mem G (by simp), linCoeff_self]
  intro K hK hKG
  rw [mem_filter] at hK
  rw [linCoeff_eq_zero_of_card_innerCuts_le_two hG (ssubset_of_subset_of_ne hK.2 (Ne.symm hKG)),
    zero_smul]


/-! ### The main theorem -/

variable (X) in
/-- **Haldane linearisation and diagonalisation of discrete-time single-crossover
recombination** (von Wangenheim, Baake and Baake 2010). The sites `0, 1, …, n` carry types from
finite sets `X 0, …, X n`, link `k : Fin n` (the source's `α = k + 1/2`) lies between sites `k`
and `k + 1`, and the crossover probabilities satisfy `ρ k > 0` at every link and `∑_k ρ k ≤ 1`.
A population is a probability distribution `p` on `X 0 × ⋯ × X n`, and one generation of
single-crossover recombination maps it to `Φ(p) = p + ∑_k ρ_k (R_k(p) - p)`
(`recombinationStep`). For every population `p`:

1. `R_k(p)` is the product of the marginals of `p` on the sites at or before link `k` and on the
   sites after it; `R_∅(p) = p` and `R_{G ∪ {k}}(p) = R_k(R_G(p))`, so that `R_G` is the
   composition of the `R_k`, `k ∈ G`;
2. (Möbius inversion) `R_H(p) = ∑_{G ⊇ H} T_G(p)` for the linkage-disequilibrium operators
   `T_G = ∑_{H ⊇ G} (-1)^{|H \ G|} R_H`;
3. (linearisation) `T_G(Φ(p)) = ∑_{K ⊇ G} z(G, K) T_K(p)` with the coefficients `z = linCoeff ρ`;
4. (diagonalisation) `U_G(Φ(p)) = λ_G U_G(p)` for the operators
   `U_G = ∑_{H ⊇ G} c(G, H) T_H` (`eigenOperator`), and `T_G(p) = ∑_{H ⊇ G} c*(G, H) U_H(p)`;
5. (solution) `Φ^t(p) = ∑_G a_G(t) R_G(p)` for every `t`, with
   `a_G(t) = ∑_{M ⊆ G} (-1)^{|G \ M|} ∑_{H ⊆ M} ∑_{K ⊆ H} c(H, M) λ_H^t c*(K, H)`;
6. if every block of `G` has at most two inner links (every segment of `G` contains at most two
   links), then `T_G(Φ(p)) = λ_G T_G(p)`;
7. (limit) `R_L(p) = ⊗_i π_i p` is the product of the one-site marginals of `p`, and
   `∑_x |Φ^t(p)(x) - R_L(p)(x)| ≤ C r^t` for every `t`, for some `C` and `0 ≤ r < 1`.

Moreover, `z(∅, ∅) = 1 - ∑_k ρ_k`; for `G ⊆ K`, `z(G, K)` is the product, over the blocks `B`
of `G`, of the coefficients `z^{(B)}(∅, K ∩ I_B)` of the subsystems `B` with links
`I_B = innerCuts B` (the segments into which `G` cuts the links); `z(G, G) = λ_G`, where
`λ_G = ∏_{B ∈ blocks G} (1 - ∑_{k ∈ I_B} ρ_k)` (`eigenvalue`) is the probability that
independent single-crossover events `ω B`, one in each block `B` of `G` with law
`crossoverLaw ρ`, all avoid the links inside their blocks (no further crossover inside any
segment of `G`); `λ_G < λ_H` for `G ⊊ H`; the coefficients `c = eigenCoeff ρ` satisfy
`c(G, G) = 1` and `c(G, H) = (∑_{H ⊋ K ⊇ G} c(G, K) z(K, H)) / (λ_G - λ_H)` for `H ⊋ G`; and
the coefficients `c* = invCoeff ρ` of the inverse transformation satisfy `c*(G, G) = 1` and
`c*(G, K) = -∑_{K ⊋ H ⊇ G} c*(G, H) c(H, K)` for `K ⊋ G`.

These are the source's Proposition 1 (composition, eq. (6)) and eqs. (2), (3), (10), (11) and
(14), Theorem 5, eq. (42), Lemma 5, Theorem 6, eq. (46) with Theorem 8, Theorem 7 and
Proposition 7. -/
theorem haldane_linearisation_diagonalisation (ρ : Fin n → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hρ1 : ∑ k, ρ k ≤ 1) :
    (∀ p : (∀ i, X i) → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (∀ k x, recombinator {k} p x =
        marginalAt (lowerPart k univ) p x * marginalAt (upperPart k univ) p x) ∧
      recombinator ∅ p = p ∧
      (∀ k G, recombinator (insert k G) p = recombinator {k} (recombinator G p)) ∧
      (∀ H, recombinator H p = ∑ G with H ⊆ G, ldOperator G p) ∧
      (∀ G, ldOperator G (recombinationStep ρ p) =
        ∑ K with G ⊆ K, linCoeff ρ G K • ldOperator K p) ∧
      (∀ G, eigenOperator ρ G (recombinationStep ρ p) = eigenvalue ρ G • eigenOperator ρ G p) ∧
      (∀ G, ldOperator G p = ∑ H with G ⊆ H, invCoeff ρ G H • eigenOperator ρ H p) ∧
      (∀ t, (recombinationStep ρ)^[t] p = ∑ G, solutionCoeff ρ G t • recombinator G p) ∧
      (∀ G, (∀ B ∈ blocks G, #(innerCuts B) ≤ 2) →
        ldOperator G (recombinationStep ρ p) = eigenvalue ρ G • ldOperator G p) ∧
      (∀ x, recombinator univ p x = ∏ i, marginalAt {i} p x) ∧
      ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ t : ℕ,
        ∑ x, |(recombinationStep ρ)^[t] p x - recombinator univ p x| ≤ C * r ^ t) ∧
    linCoeff ρ ∅ ∅ = 1 - ∑ k, ρ k ∧
    (∀ G K, G ⊆ K → linCoeff ρ G K = ∏ B ∈ blocks G, linCoeffIn ρ B ∅ (K ∩ innerCuts B)) ∧
    (∀ G, linCoeff ρ G G = eigenvalue ρ G) ∧
    (∀ G, eigenvalue ρ G = ∑ ω : blocks G → Option (Fin n),
      ∏ B, (if Avoids (innerCuts B.1) (ω B) then crossoverLaw ρ (ω B) else 0)) ∧
    (∀ G H, G ⊂ H → eigenvalue ρ G < eigenvalue ρ H) ∧
    (∀ G, eigenCoeff ρ G G = 1) ∧
    (∀ G H, G ⊂ H → eigenCoeff ρ G H = (∑ K ∈ H.powerset with G ⊆ K ∧ K ≠ H,
      eigenCoeff ρ G K * linCoeff ρ K H) / (eigenvalue ρ G - eigenvalue ρ H)) ∧
    (∀ G, invCoeff ρ G G = 1) ∧
    (∀ G K, G ⊂ K → invCoeff ρ G K = -∑ H ∈ K.powerset with G ⊆ H ∧ H ≠ K,
      invCoeff ρ G H * eigenCoeff ρ H K) := by
  refine ⟨fun p _ hp => ⟨fun k x => recombinator_singleton k p x, recombinator_empty p,
    fun k G => recombinator_insert hp k G, fun H => funext fun x => ?_,
    fun G => ldOperator_recombinationStep hp ρ G,
    fun G => eigenOperator_recombinationStep hρ hρ1 hp G,
    fun G => ldOperator_eq_sum_invCoeff ρ G p,
    fun t => iterate_eq_sum_solutionCoeff hρ hρ1 hp t,
    fun G hG => ldOperator_recombinationStep_of_card_le_two hp ρ hG,
    fun x => recombinator_univ p x, exists_sum_abs_iterate_sub_le hρ hρ1 hp⟩,
    linCoeff_empty_empty ρ, fun G K hGK => linCoeff_eq_prod hGK, linCoeff_self ρ,
    eigenvalue_eq_sum ρ, fun G H hGH => eigenvalue_lt_eigenvalue hρ hρ1 hGH, eigenCoeff_self ρ,
    fun G H hGH => eigenCoeff_of_ssubset ρ hGH, invCoeff_self ρ,
    fun G K hGK => invCoeff_of_ssubset ρ hGK⟩
  rw [recombinator_eq_sum_ldOperator, Finset.sum_apply]

end Domains.Biology.PopulationGenetics.SingleCrossoverDiscrete
