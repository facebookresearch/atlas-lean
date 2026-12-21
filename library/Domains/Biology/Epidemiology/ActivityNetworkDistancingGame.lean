/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MeanFieldEquilibrium
public import MathlibExt.GameTheory.SymmetricGame
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Nash equilibria of the activity-network social distancing game

Each individual of a population spreads its participation over a finite set `ι` of activities:
a strategy is a point `x` of the standard simplex `S` (`Convexity.StdSimplex ℝ ι`), whose
coordinate `x i` is the frequency of participation in activity `i`. Activity `i` has a contact
value `α i`, and a connectivity matrix `A` records which activities meet. An individual with
strategy `y` in a population with average strategy `x` makes `yᵀ A^α x = y ⬝ᵥ (A^α *ᵥ x)`
contacts, where `A^α i j = A i j (α i + α j) / 2` (`weightedConnectivity`), and seeks to make as
few as possible: `x` is a (symmetric) Nash equilibrium (`IsNashEquilibrium`) when no strategy
makes fewer contacts against `x` than `x` itself.

These equilibria are the symmetric Nash equilibria of the symmetric bimatrix game whose row
player's payoff matrix is `-A^α` (`isNashEquilibrium_iff_isSymmetricBimatrixNash`), and the mean
field equilibria of the cost `m ↦ A^α *ᵥ m` of the activities against a population distribution
`m` (`isNashEquilibrium_iff_isMeanFieldEquilibrium`). The best-response condition
`MathlibExt.GameTheory.LemkeHowsonWanted.isBimatrixNash_iff` characterizes them by the payoffs
`pᵢ(x) = (A^α *ᵥ x) i` of the activities (`isNashEquilibrium_iff`, for any real `α` and `A`).

## Main results

* `nash_equilibria`: Theorems 1 and 2 of Wu (2021), for contact values `α i > 0` and a symmetric
  `0`/`1` connectivity matrix `A` with `A i i = 1`. The weighted matrix is `A^α = (AW + WA) / 2`
  with `W = diag α`. A strategy is a Nash equilibrium iff the activities it uses have one common
  payoff `λ*` and the others a payoff at least `λ*`, and then `λ* = xᵀ A^α x`. For groups of
  activities, not all empty, with no connections between different groups, each regular of
  degree `rᵢ` with one contact value `αᵢ`, and for `1 / λ* = ∑ᵢ mᵢ / (αᵢ (rᵢ + 1))`, the vectors
  that vanish off the groups, are positive on them and give each of their activities the payoff
  `λ*` exist, have the group totals `λ* mᵢ / (αᵢ (rᵢ + 1))` and lie in `S`; they are Nash
  equilibria with `λ*` contacts once every other activity has a payoff at least `λ*`. For single
  activities this gives `x i = λ* / α i` with `1 / λ* = ∑ 1 / α i`.

## References

* Z. Wu, "Social distancing is a social dilemma game played by every individual against his/her
  population", PLoS ONE 16 (2021) e0255543, Methods, "Analysis general", Theorem 1, "Analysis
  1: Maximal independent sets of activities" and "Analysis 2: Maximal dependent sets of
  activities", Theorem 2 and its proof; <https://doi.org/10.1371/journal.pone.0255543>.
-/

@[expose] public section

open Finset Matrix Convexity MathlibExt.GameTheory.LemkeHowsonWanted
  MathlibExt.GameTheory.MeanFieldEquilibrium

namespace Domains.Biology.Epidemiology.ActivityNetworkDistancingGame

variable {ι : Type*}

/-- **Weighted connectivity matrix of the activity-network distancing game.** For contact values
`α : ι → ℝ` of the activities `ι` and a connectivity matrix `A`, the weighted connectivity matrix
`A^α` has the entries `A^α i j = A i j * (α i + α j) / 2`: a meeting between activities `i` and
`j` has the average of their contact values. The definition takes any real `α` and `A`.

Source: Z. Wu, "Social distancing is a social dilemma game played by every individual against
his/her population", PLoS ONE 16 (2021) e0255543, Methods, "Analysis general" (the matrix
`A^α = {A_{i,j} (α_i + α_j)/2}`). -/
noncomputable def weightedConnectivity (α : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => A i j * (α i + α j) / 2

variable [Fintype ι]

/-- **Nash equilibrium of the activity-network distancing game.** For contact values `α` and a
connectivity matrix `A` on a finite set `ι` of activities, a strategy `x`, a point of the
standard simplex `S` (`Convexity.StdSimplex ℝ ι`: frequencies `x i ≥ 0` of participation in the
activities, with sum `1`), is a (symmetric) Nash equilibrium when every strategy `y` makes at
least as many contacts against the population strategy `x` as `x` itself:
`xᵀ A^α x ≤ yᵀ A^α x` for all `y ∈ S`, where `A^α` is `weightedConnectivity α A` and the
contacts of `y` against `x` are `yᵀ A^α x = y ⬝ᵥ (A^α *ᵥ x)`. The definition takes any real `α`
and `A`. Compare `MathlibExt.GameTheory.LemkeHowsonWanted.IsSymmetricBimatrixNash` (payoff matrix
`-A^α`) and `MathlibExt.GameTheory.MeanFieldEquilibrium.IsMeanFieldEquilibrium` (cost
`m ↦ A^α *ᵥ m`).

Source: Z. Wu, "Social distancing is a social dilemma game played by every individual against
his/her population", PLoS ONE 16 (2021) e0255543, Methods, "Analysis general" (the contacts
`π(x, y) = xᵀ A^α y` and the equilibrium condition `π(x*, x*) ≤ π(x, x*)` for all `x ∈ S`). -/
def IsNashEquilibrium (α : ι → ℝ) (A : Matrix ι ι ℝ) (x : StdSimplex ℝ ι) : Prop :=
  ∀ y : StdSimplex ℝ ι, ⇑x.weights ⬝ᵥ (weightedConnectivity α A *ᵥ ⇑x.weights) ≤
    ⇑y.weights ⬝ᵥ (weightedConnectivity α A *ᵥ ⇑x.weights)

-- `A^α = (A W + W A) / 2` with `W = diag α`.
theorem weightedConnectivity_eq_half_smul [DecidableEq ι] (α : ι → ℝ) (A : Matrix ι ι ℝ) :
    weightedConnectivity α A = (1 / 2 : ℝ) • (A * diagonal α + diagonal α * A) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    weightedConnectivity, of_apply, smul_eq_mul]
  ring

-- The bimatrix payoff of `-M` is minus the contacts `yᵀ M x`.
private theorem bilinPayoff_neg_eq (M : Matrix ι ι ℝ) (y x : StdSimplex ℝ ι) :
    bilinPayoff (fun i j => -M i j) y x = -(⇑y.weights ⬝ᵥ (M *ᵥ ⇑x.weights)) := by
  rw [bilinPayoff_eq_left]
  simp only [dotProduct, mulVec_apply_eq_sum, neg_mul, sum_neg_distrib, mul_neg]

-- The Nash equilibria of the distancing game are the symmetric Nash equilibria of the symmetric
-- bimatrix game whose row player's payoff matrix is `-A^α`.
theorem isNashEquilibrium_iff_isSymmetricBimatrixNash (α : ι → ℝ) (A : Matrix ι ι ℝ)
    (x : StdSimplex ℝ ι) :
    IsNashEquilibrium α A x ↔
      IsSymmetricBimatrixNash (fun i j => -weightedConnectivity α A i j) x := by
  simp only [isSymmetricBimatrixNash_iff, bilinPayoff_neg_eq, neg_le_neg_iff, IsNashEquilibrium]

-- The Nash equilibria of the distancing game are the mean field equilibria of the cost
-- `m ↦ A^α *ᵥ m`: activity `j` costs `pⱼ(m)` against the population distribution `m`.
theorem isNashEquilibrium_iff_isMeanFieldEquilibrium (α : ι → ℝ) (A : Matrix ι ι ℝ)
    (x : StdSimplex ℝ ι) :
    IsNashEquilibrium α A x ↔
      IsMeanFieldEquilibrium (fun m => weightedConnectivity α A *ᵥ m) ⇑x.weights := by
  constructor
  · intro h
    refine ⟨weights_isProb x, fun m' hm' => ?_⟩
    simpa only [dotProduct, StdSimplex.ofWeights_weights, mul_comm (x.weights _),
      mul_comm (m' _)] using h (StdSimplex.ofWeights m' hm'.1 hm'.2)
  · rintro ⟨-, h⟩ y
    simpa only [dotProduct, mul_comm (x.weights _), mul_comm (y.weights _)] using
      h y.weights (weights_isProb y)

-- The best-response condition: `x` is a Nash equilibrium iff every activity it uses has the
-- least payoff `pᵢ(x) = (A^α x)ᵢ`.
theorem isNashEquilibrium_iff_forall_le (α : ι → ℝ) (A : Matrix ι ι ℝ) (x : StdSimplex ℝ ι) :
    IsNashEquilibrium α A x ↔ ∀ i, x.weights i ≠ 0 → ∀ i',
      (weightedConnectivity α A *ᵥ x.weights) i ≤ (weightedConnectivity α A *ᵥ x.weights) i' := by
  rw [isNashEquilibrium_iff_isSymmetricBimatrixNash, IsSymmetricBimatrixNash, isBimatrixNash_iff]
  simp only [bestResponses₁, bestResponses₂, mem_filter, mem_univ, true_and, mulVec_apply_eq_sum,
    neg_mul, mul_neg, sum_neg_distrib, neg_le_neg_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun j hj j' => ?_⟩
    simpa only [mul_comm (x.weights _)] using h j hj j'

-- Theorem 1 of the source, for any real contact values and matrix.
theorem isNashEquilibrium_iff (α : ι → ℝ) (A : Matrix ι ι ℝ) (x : StdSimplex ℝ ι) :
    IsNashEquilibrium α A x ↔ ∃ lam : ℝ,
      (∀ j, 0 < x.weights j → (weightedConnectivity α A *ᵥ x.weights) j = lam) ∧
        ∀ j, x.weights j = 0 → lam ≤ (weightedConnectivity α A *ᵥ x.weights) j := by
  rw [isNashEquilibrium_iff_forall_le]
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ := x.support_weights_nonempty
    rw [Finsupp.mem_support_iff] at hi₀
    exact ⟨_, fun j hj => le_antisymm (h j hj.ne' i₀) (h i₀ hi₀ j), fun j _ => h i₀ hi₀ j⟩
  · rintro ⟨lam, hpos, hzero⟩ i hi i'
    rw [hpos i (lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hi))]
    rcases (x.weights_nonneg i').lt_or_eq with h | h
    · exact (hpos i' h).ge
    · exact hzero i' h.symm

-- A common payoff `λ` of the activities that `x` uses is its number of contacts `xᵀ A^α x`.
theorem eq_dotProduct_of_forall_pos (α : ι → ℝ) (A : Matrix ι ι ℝ) (x : StdSimplex ℝ ι)
    {lam : ℝ} (h : ∀ j, 0 < x.weights j → (weightedConnectivity α A *ᵥ x.weights) j = lam) :
    lam = ⇑x.weights ⬝ᵥ (weightedConnectivity α A *ᵥ ⇑x.weights) := by
  have hterm : ∀ j, x.weights j * (weightedConnectivity α A *ᵥ x.weights) j =
      x.weights j * lam := by
    intro j
    rcases (x.weights_nonneg j).lt_or_eq with hj | hj
    · rw [h j hj]
    · rw [← hj, zero_mul, zero_mul]
  rw [dotProduct, sum_congr rfl fun j _ => hterm j, ← sum_mul, x.total_of_fintype, one_mul]

section Groups

variable [DecidableEq ι] {κ : Type*}

omit [Fintype ι] in
-- For a `0`/`1` matrix with unit diagonal and `j ∈ s`,
-- `∑_{k ∈ s} A j k x k = x j + ∑_{k ∈ s, k ≠ j, A j k = 1} x k`.
private theorem sum_mul_eq_add_sum_filter {A : Matrix ι ι ℝ}
    (h01 : ∀ j k, A j k = 0 ∨ A j k = 1) (hdiag : ∀ j, A j j = 1) {s : Finset ι} {j : ι}
    (hj : j ∈ s) (x : ι → ℝ) :
    ∑ k ∈ s, A j k * x k = x j + ∑ k ∈ s with k ≠ j ∧ A j k = 1, x k := by
  have hterm : ∀ k, A j k * x k =
      (if k = j then x k else 0) + (if k ≠ j ∧ A j k = 1 then x k else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp [hdiag]
    · rcases h01 j k with h | h <;> simp [hk, h]
  rw [sum_congr rfl fun k _ => hterm k, sum_add_distrib, sum_ite_eq', ite_eq_left hj, sum_filter]

-- The payoff of an activity `j` of the group `V i`, for a strategy vanishing off the groups.
private theorem mulVec_apply_of_mem {α : ι → ℝ} {A : Matrix ι ι ℝ}
    (h01 : ∀ j k, A j k = 0 ∨ A j k = 1) (hdiag : ∀ j, A j j = 1) {V : κ → Finset ι}
    {c : κ → ℝ} (hindep : ∀ i i', i ≠ i' → ∀ j ∈ V i, ∀ k ∈ V i', A j k = 0)
    (hc : ∀ i, ∀ j ∈ V i, α j = c i) {x : ι → ℝ} (hx : ∀ j, (∀ i, j ∉ V i) → x j = 0)
    {i : κ} {j : ι} (hj : j ∈ V i) :
    (weightedConnectivity α A *ᵥ x) j =
      c i * (x j + ∑ k ∈ V i with k ≠ j ∧ A j k = 1, x k) := by
  have hterm : ∀ k, weightedConnectivity α A j k * x k =
      if k ∈ V i then c i * (A j k * x k) else 0 := by
    intro k
    by_cases hk : k ∈ V i
    · rw [ite_eq_left hk, weightedConnectivity, of_apply, hc i j hj, hc i k hk]
      ring
    · rw [ite_eq_right hk]
      by_cases hk' : ∃ i', k ∈ V i'
      · obtain ⟨i', hk'⟩ := hk'
        have hii' : i ≠ i' := fun h => hk (h ▸ hk')
        rw [weightedConnectivity, of_apply, hindep i i' hii' j hj k hk']
        ring
      · push Not at hk'
        rw [hx k hk', mul_zero]
  rw [mulVec_apply_eq_sum, sum_congr rfl fun k _ => hterm k, sum_ite_mem, univ_inter, ← mul_sum,
    sum_mul_eq_add_sum_filter h01 hdiag hj]

omit [Fintype ι] in
-- Summing the equations of a regular group counts each member `r + 1` times.
private theorem sum_add_sum_filter_eq {A : Matrix ι ι ℝ} (hsymm : A.IsSymm) {s : Finset ι}
    {r : ℕ} (hreg : ∀ j ∈ s, #{k ∈ s | k ≠ j ∧ A j k = 1} = r) (x : ι → ℝ) :
    ∑ j ∈ s, (x j + ∑ k ∈ s with k ≠ j ∧ A j k = 1, x k) = (r + 1) * ∑ j ∈ s, x j := by
  rw [sum_add_distrib]
  have h2 : ∑ j ∈ s, ∑ k ∈ s with k ≠ j ∧ A j k = 1, x k = r * ∑ k ∈ s, x k := by
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hcard : #{j ∈ s | k ≠ j ∧ A j k = 1} = r := by
      rw [← hreg k hk]
      congr 1
      exact filter_congr fun y _ => by rw [hsymm.apply k y, ne_comm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcard]
  rw [h2]
  ring

-- With no connections between different groups, the groups are disjoint, and a vector vanishing
-- off them sums to the sum of its group totals.
omit [DecidableEq ι] in
private theorem sum_eq_sum_sum [Fintype κ] {A : Matrix ι ι ℝ} (hdiag : ∀ j, A j j = 1)
    {V : κ → Finset ι} (hindep : ∀ i i', i ≠ i' → ∀ j ∈ V i, ∀ k ∈ V i', A j k = 0) {x : ι → ℝ}
    (hx : ∀ j, (∀ i, j ∉ V i) → x j = 0) :
    ∑ j, x j = ∑ i, ∑ j ∈ V i, x j := by
  classical
  have hdisj : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint V := by
    intro i _ i' _ hii'
    rw [Function.onFun, disjoint_left]
    intro j hj hj'
    have h := hindep i i' hii' j hj j hj'
    rw [hdiag j] at h
    exact one_ne_zero h
  rw [← sum_biUnion hdisj]
  exact (sum_subset (subset_univ _) fun j _ hj =>
    hx j fun i hi => hj (mem_biUnion.2 ⟨i, mem_univ i, hi⟩)).symm

omit [Fintype ι] [DecidableEq ι] in
-- `1 / λ = ∑ᵢ mᵢ / (αᵢ (rᵢ + 1)) > 0` when some group is nonempty, so `λ > 0`.
private theorem lam_pos [Fintype κ] {α : ι → ℝ} (hα : ∀ j, 0 < α j) {V : κ → Finset ι} {c : κ → ℝ}
    {r : κ → ℕ} (hc : ∀ i, ∀ j ∈ V i, α j = c i) (hne : ∃ i, (V i).Nonempty) {lam : ℝ}
    (hlam : 1 / lam = ∑ i, ((V i).card : ℝ) / (c i * (r i + 1))) : 0 < lam := by
  have hterm : ∀ i, 0 ≤ ((V i).card : ℝ) / (c i * (r i + 1)) := by
    intro i
    rcases (V i).eq_empty_or_nonempty with h | ⟨j, hj⟩
    · simp [h]
    · have : 0 < c i := hc i j hj ▸ hα j
      positivity
  obtain ⟨i₀, j₀, hj₀⟩ := hne
  have hpos : 0 < ((V i₀).card : ℝ) / (c i₀ * (r i₀ + 1)) := by
    have hc₀ : 0 < c i₀ := hc i₀ j₀ hj₀ ▸ hα j₀
    have hm₀ : (0 : ℝ) < (V i₀).card := by exact_mod_cast card_pos.2 ⟨j₀, hj₀⟩
    positivity
  have h : 0 < 1 / lam :=
    hlam ▸ hpos.trans_le (single_le_sum (fun i _ => hterm i) (mem_univ i₀))
  exact one_div_pos.1 h

omit [Fintype ι] in
-- The uniform choice `x j = λ / (αᵢ (rᵢ + 1))` on the group `V i`.
private theorem exists_uniform [Finite κ] {α : ι → ℝ} {A : Matrix ι ι ℝ} (hα : ∀ j, 0 < α j)
    (hdiag : ∀ j, A j j = 1) {V : κ → Finset ι} {c : κ → ℝ} {r : κ → ℕ}
    (hindep : ∀ i i', i ≠ i' → ∀ j ∈ V i, ∀ k ∈ V i', A j k = 0)
    (hreg : ∀ i, ∀ j ∈ V i, #{k ∈ V i | k ≠ j ∧ A j k = 1} = r i)
    (hc : ∀ i, ∀ j ∈ V i, α j = c i) {lam : ℝ} (hlam : 0 < lam) :
    ∃ x : ι → ℝ, (∀ j, (∀ i, j ∉ V i) → x j = 0) ∧
      ∀ i, ∀ j ∈ V i, x j = lam / (c i * (r i + 1)) ∧ 0 < x j ∧
        x j + ∑ k ∈ V i with k ≠ j ∧ A j k = 1, x k = lam / c i := by
  have := Fintype.ofFinite κ
  have hdisj : ∀ i i' j, j ∈ V i → j ∈ V i' → i = i' := by
    intro i i' j hi hi'
    by_contra h
    have h' := hindep i i' h j hi j hi'
    rw [hdiag] at h'
    exact one_ne_zero h'
  set x : ι → ℝ := fun j => ∑ i, if j ∈ V i then lam / (c i * (r i + 1)) else 0 with hx
  have hval : ∀ i, ∀ k ∈ V i, x k = lam / (c i * (r i + 1)) := by
    intro i k hk
    simp only [hx]
    rw [sum_eq_single i (fun i' _ hi' => ite_eq_right fun h => hi' (hdisj i' i k h hk))
      (fun h => absurd (mem_univ i) h), ite_eq_left hk]
  have hzero : ∀ j, (∀ i, j ∉ V i) → x j = 0 := by
    intro j hj
    simp only [hx]
    exact sum_eq_zero fun i _ => ite_eq_right (hj i)
  refine ⟨x, hzero, fun i j hj => ⟨hval i j hj, ?_, ?_⟩⟩
  · have hci : 0 < c i := hc i j hj ▸ hα j
    rw [hval i j hj]
    positivity
  · have hci : c i ≠ 0 := (hc i j hj ▸ hα j).ne'
    have hr : (r i : ℝ) + 1 ≠ 0 := by positivity
    rw [hval i j hj, sum_congr rfl fun k hk => hval i k (mem_filter.1 hk).1, sum_const,
      hreg i j hj, nsmul_eq_mul]
    field_simp
    ring

-- Theorem 2 of the source, for groups indexed by any finite type: the group totals, membership
-- in the simplex, and the equilibrium, with the maximality of the groups.
private theorem groups_conclusions [Fintype κ] {α : ι → ℝ} {A : Matrix ι ι ℝ} (hα : ∀ j, 0 < α j)
    (hsymm : A.IsSymm) (h01 : ∀ j k, A j k = 0 ∨ A j k = 1) (hdiag : ∀ j, A j j = 1)
    {V : κ → Finset ι} {c : κ → ℝ} {r : κ → ℕ}
    (hindep : ∀ i i', i ≠ i' → ∀ j ∈ V i, ∀ k ∈ V i', A j k = 0)
    (hreg : ∀ i, ∀ j ∈ V i, #{k ∈ V i | k ≠ j ∧ A j k = 1} = r i)
    (hc : ∀ i, ∀ j ∈ V i, α j = c i) {lam : ℝ} (hne : ∃ i, (V i).Nonempty)
    (hlam : 1 / lam = ∑ i, ((V i).card : ℝ) / (c i * (r i + 1))) {x : ι → ℝ}
    (hx0 : ∀ j, (∀ i, j ∉ V i) → x j = 0) (hxpos : ∀ i, ∀ j ∈ V i, 0 < x j)
    (heq : ∀ i, ∀ j ∈ V i, x j + ∑ k ∈ V i with k ≠ j ∧ A j k = 1, x k = lam / c i) :
    (∀ i, ∑ j ∈ V i, x j = lam * (V i).card / (c i * (r i + 1))) ∧
    (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧
    ((∀ j, (∀ i, j ∉ V i) → lam ≤ (weightedConnectivity α A *ᵥ x) j) →
      (∃ σ : StdSimplex ℝ ι, ⇑σ.weights = x ∧ IsNashEquilibrium α A σ) ∧
        x ⬝ᵥ (weightedConnectivity α A *ᵥ x) = lam ∧
        ∀ j, (∀ i, j ∉ V i) → ∃ i, ∃ k ∈ V i, A j k = 1) := by
  have hlam0 : 0 < lam := lam_pos hα hc hne hlam
  have hsum : ∀ i, ∑ j ∈ V i, x j = lam * (V i).card / (c i * (r i + 1)) := by
    intro i
    have h := sum_add_sum_filter_eq hsymm (hreg i) x
    rw [sum_congr rfl (heq i), sum_const, nsmul_eq_mul] at h
    have hr : ((r i : ℝ) + 1) ≠ 0 := by positivity
    have hS : ∑ j ∈ V i, x j = (V i).card * (lam / c i) / (r i + 1) := by
      rw [eq_div_iff hr, mul_comm, h]
    rw [hS, mul_div_assoc', div_div, mul_comm ((V i).card : ℝ) lam]
  have hnonneg : ∀ j, 0 ≤ x j := by
    intro j
    by_cases hj : ∃ i, j ∈ V i
    · obtain ⟨i, hi⟩ := hj
      exact (hxpos i j hi).le
    · push Not at hj
      rw [hx0 j hj]
  have htotal : ∑ j, x j = 1 := by
    rw [sum_eq_sum_sum hdiag hindep hx0, sum_congr rfl fun i _ => hsum i]
    simp_rw [mul_div_assoc]
    rw [← mul_sum, ← hlam, mul_one_div_cancel hlam0.ne']
  refine ⟨hsum, hnonneg, htotal, fun hout => ?_⟩
  have hpay : ∀ i, ∀ j ∈ V i, (weightedConnectivity α A *ᵥ x) j = lam := by
    intro i j hj
    have hci : c i ≠ 0 := (hc i j hj ▸ hα j).ne'
    rw [mulVec_apply_of_mem h01 hdiag hindep hc hx0 hj, heq i j hj, mul_div_cancel₀ _ hci]
  obtain ⟨σ, hσ⟩ : ∃ σ : StdSimplex ℝ ι, ⇑σ.weights = x :=
    ⟨StdSimplex.ofWeights x hnonneg htotal, funext (StdSimplex.ofWeights_weights x hnonneg htotal)⟩
  have hpos : ∀ j, 0 < σ.weights j → (weightedConnectivity α A *ᵥ σ.weights) j = lam := by
    intro j hj
    rw [hσ] at hj ⊢
    by_cases hj' : ∃ i, j ∈ V i
    · obtain ⟨i, hi⟩ := hj'
      exact hpay i j hi
    · push Not at hj'
      rw [hx0 j hj'] at hj
      exact absurd hj (lt_irrefl 0)
  have hzero : ∀ j, σ.weights j = 0 → lam ≤ (weightedConnectivity α A *ᵥ σ.weights) j := by
    intro j hj
    rw [hσ] at hj ⊢
    by_cases hj' : ∃ i, j ∈ V i
    · obtain ⟨i, hi⟩ := hj'
      exact absurd hj (hxpos i j hi).ne'
    · push Not at hj'
      exact hout j hj'
  have hcontacts := eq_dotProduct_of_forall_pos α A σ hpos
  rw [hσ] at hcontacts
  refine ⟨⟨σ, hσ, (isNashEquilibrium_iff α A σ).2 ⟨lam, hpos, hzero⟩⟩, hcontacts.symm,
    fun j hj => ?_⟩
  by_contra hcon
  push Not at hcon
  have hp0 : (weightedConnectivity α A *ᵥ x) j = 0 := by
    rw [mulVec_apply_eq_sum]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : ∃ i, k ∈ V i
    · obtain ⟨i, hi⟩ := hk
      have hjk : A j k = 0 := (h01 j k).resolve_right (hcon i k hi)
      rw [weightedConnectivity, of_apply, hjk]
      ring
    · push Not at hk
      rw [hx0 k hk, mul_zero]
  have := hout j hj
  linarith

omit [Fintype ι] in
-- A single activity has no other activity in its group.
private theorem filter_singleton_self_eq_empty (A : Matrix ι ι ℝ) (j : ι) :
    ({k ∈ ({j} : Finset ι) | k ≠ j ∧ A j k = 1} : Finset ι) = ∅ := by
  rw [filter_singleton, ite_eq_right fun h => h.1 rfl]

omit [DecidableEq ι] in
-- The case of single activities: Theorem 2 for the groups `{j}`, `j ∈ V`, with `rⱼ = 0`.
private theorem singletons_conclusions {α : ι → ℝ} {A : Matrix ι ι ℝ} (hα : ∀ j, 0 < α j)
    (hsymm : A.IsSymm) (h01 : ∀ j k, A j k = 0 ∨ A j k = 1) (hdiag : ∀ j, A j j = 1)
    {V : Finset ι} {lam : ℝ} (hindep : ∀ j ∈ V, ∀ k ∈ V, j ≠ k → A j k = 0) (hne : V.Nonempty)
    (hlam : 1 / lam = ∑ j ∈ V, 1 / α j) {x : ι → ℝ} (hx0 : ∀ j ∉ V, x j = 0) :
    ((∀ j ∈ V, (weightedConnectivity α A *ᵥ x) j = lam) ↔ ∀ j ∈ V, x j = lam / α j) ∧
    ((∀ j ∈ V, x j = lam / α j) → (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧
      ((∀ j ∉ V, lam ≤ (weightedConnectivity α A *ᵥ x) j) →
        (∃ σ : StdSimplex ℝ ι, ⇑σ.weights = x ∧ IsNashEquilibrium α A σ) ∧
          x ⬝ᵥ (weightedConnectivity α A *ᵥ x) = lam)) := by
  classical
  let W : V → Finset ι := fun v => {v.1}
  have hW : ∀ v j, j ∈ W v ↔ j = v.1 := fun v j => mem_singleton
  have hindep' : ∀ v v' : V, v ≠ v' → ∀ j ∈ W v, ∀ k ∈ W v', A j k = 0 := by
    intro v v' hvv' j hj k hk
    rw [hW] at hj hk
    subst hj hk
    exact hindep v.1 v.2 v'.1 v'.2 fun h => hvv' (Subtype.ext h)
  have hreg' : ∀ v : V, ∀ j ∈ W v, #{k ∈ W v | k ≠ j ∧ A j k = 1} = (fun _ => 0) v := by
    intro v j hj
    rw [hW] at hj
    subst hj
    rw [filter_singleton_self_eq_empty, card_empty]
  have hc' : ∀ v : V, ∀ j ∈ W v, α j = α v.1 := by
    intro v j hj
    rw [(hW v j).1 hj]
  have hout : ∀ j, (∀ v : V, j ∉ W v) ↔ j ∉ V := by
    intro j
    simp only [hW]
    exact ⟨fun h hj => h ⟨j, hj⟩ rfl, fun h v hv => h (hv ▸ v.2)⟩
  have hx0' : ∀ j, (∀ v : V, j ∉ W v) → x j = 0 := fun j hj => hx0 j ((hout j).1 hj)
  have hpay : ∀ j ∈ V, (weightedConnectivity α A *ᵥ x) j = α j * x j := by
    intro j hj
    rw [mulVec_apply_of_mem h01 hdiag hindep' hc' hx0' (i := ⟨j, hj⟩) (mem_singleton_self j)]
    simp only [W, filter_singleton_self_eq_empty, sum_empty, add_zero]
  refine ⟨⟨fun h j hj => ?_, fun h j hj => ?_⟩, fun hval => ?_⟩
  · rw [eq_div_iff (hα j).ne', mul_comm, ← hpay j hj, h j hj]
  · rw [hpay j hj, h j hj, mul_div_cancel₀ _ (hα j).ne']
  have hne' : ∃ v : V, (W v).Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨⟨j, hj⟩, singleton_nonempty j⟩
  have hlam' : 1 / lam =
      ∑ v : V, ((W v).card : ℝ) / (α v.1 * (((fun _ => 0) v : ℕ) + 1)) := by
    simp only [W, card_singleton, Nat.cast_one, Nat.cast_zero, zero_add, mul_one]
    rw [hlam]
    exact (sum_coe_sort V fun j => 1 / α j).symm
  have hxpos' : ∀ v : V, ∀ j ∈ W v, 0 < x j := by
    intro v j hj
    rw [hW] at hj
    subst hj
    have hlam0 : 0 < lam := lam_pos hα hc' hne' hlam'
    rw [hval v.1 v.2]
    exact div_pos hlam0 (hα v.1)
  have heq' : ∀ v : V, ∀ j ∈ W v,
      x j + ∑ k ∈ W v with k ≠ j ∧ A j k = 1, x k = lam / α v.1 := by
    intro v j hj
    rw [hW] at hj
    subst hj
    simp only [W, filter_singleton_self_eq_empty, sum_empty, add_zero]
    exact hval v.1 v.2
  obtain ⟨-, hnonneg, htotal, hnash⟩ :=
    groups_conclusions hα hsymm h01 hdiag hindep' hreg' hc' hne' hlam' hx0' hxpos' heq'
  refine ⟨hnonneg, htotal, fun hout' => ?_⟩
  obtain ⟨hσ, hcontacts, -⟩ := hnash fun j hj => hout' j ((hout j).1 hj)
  exact ⟨hσ, hcontacts⟩

end Groups

/-- **Nash equilibria of the activity-network distancing game.** Let `ι` be a finite set of
activities with contact values `α j > 0` and a symmetric connectivity matrix `A` with entries `0`
or `1` and `A j j = 1`, and let `S` be the standard simplex `Convexity.StdSimplex ℝ ι` of
strategies: frequencies `x j ≥ 0` of participation in the activities, with sum `1`. Let
`A^α = weightedConnectivity α A`, so `A^α j k = A j k (α j + α k) / 2`, write
`pⱼ(x) = (A^α *ᵥ x) j = ∑ₖ A^α j k x k` for the payoff of activity `j` against a vector
`x : ι → ℝ`, and `xᵀ A^α x = x ⬝ᵥ (A^α *ᵥ x)` for the contacts of a strategy `x` against itself.
Then:

1. `A^α = (A W + W A) / 2`, where `W = diag α`;
2. (Theorem 1) a strategy `x ∈ S` is a Nash equilibrium (`IsNashEquilibrium α A x`) if and only
   if there is a scalar `λ*` with `pⱼ(x) = λ*` whenever `x j > 0` and `pⱼ(x) ≥ λ*` whenever
   `x j = 0`; then every such `λ*` equals `xᵀ A^α x`, the equilibrium number of contacts;
3. (Theorem 2) let `V₁*, …, Vₘ*` (`V : Fin m → Finset ι`) be groups of activities with no
   connections between different groups (`A j k = 0` for `j ∈ Vᵢ*` and `k ∈ Vᵢ'*`, `i ≠ i'`),
   such that every activity `j` of `Vᵢ*` is connected (`A j k = 1`) to exactly `rᵢ` other
   activities `k` of `Vᵢ*` and has the contact value `α j = αᵢ` (`c i`); write
   `V* = V₁* ∪ … ∪ Vₘ*` and `mᵢ = |Vᵢ*|`. Then:
   * for every `x` with `x j = 0` for `j ∉ V*`, every scalar `λ*` and every `j ∈ Vᵢ*`,
     `pⱼ(x) = λ*` if and only if `x j + ∑_{k ∈ Vᵢ*, k ≠ j, A j k = 1} x k = λ* / αᵢ`;
   * if `V*` is nonempty and `1 / λ* = ∑ᵢ mᵢ / (αᵢ (rᵢ + 1))`, the vector with
     `x j = λ* / (αᵢ (rᵢ + 1))` for `j ∈ Vᵢ*` and `x j = 0` for `j ∉ V*` is positive on `V*` and
     satisfies these equations; and every `x` with `x j = 0` for `j ∉ V*`, `x j > 0` for
     `j ∈ V*` and these equations for every `j ∈ V*` has the group totals
     `∑_{j ∈ Vᵢ*} x j = λ* mᵢ / (αᵢ (rᵢ + 1))`, lies in `S` (`x j ≥ 0` and `∑ⱼ x j = 1`), and,
     if moreover `pⱼ(x) ≥ λ*` for every `j ∉ V*`, is a Nash equilibrium (the strategy with
     these frequencies) with `λ*` contacts, `xᵀ A^α x = λ*`; then every activity outside `V*`
     is connected to an activity of `V*` (`V*` is maximal in this sense);
4. (single activities) for a nonempty set `V*` of activities no two of which are connected,
   and `1 / λ* = ∑_{j ∈ V*} 1 / α j`, a vector `x` with `x j = 0` for `j ∉ V*` has
   `pⱼ(x) = λ*` for every `j ∈ V*` if and only if `x j = λ* / α j` for every `j ∈ V*`; such an
   `x` lies in `S` and, if `pⱼ(x) ≥ λ*` for every `j ∉ V*`, is a Nash equilibrium with `λ*`
   contacts.

Source: Z. Wu, "Social distancing is a social dilemma game played by every individual against
his/her population", PLoS ONE 16 (2021) e0255543. Methods: "Analysis general", for
`A^α = (AW + WA)/2` (item 1); Theorem 1, for the condition of item 2; "Analysis 2: Maximal
dependent sets of activities", Theorem 2 and its proof, for item 3, with `pⱼ(x*) = λ*` on `V*`,
the group totals, the value of `1/λ*` and the equilibrium (the statement of Theorem 2 assumes
only the group totals, its proof `pⱼ(x*) = λ*` for each `j ∈ V*`); "Analysis 1: Maximal
independent sets of activities", for `x*ᵢ = λ*/αᵢ`, `1/λ* = ∑_{i ∈ V*} 1/αᵢ` and the
equilibrium when `pᵢ(x*) ≥ λ*` for every `i ∉ V*` (item 4), and for the argument, made there
when all activities are separated, that an unselected activity with no connection to the
selected ones has `pᵢ(x*) = 0 < λ*`, the argument behind the maximality of `V*` in item 3.
Results: "Optimal strategies: Balancing among multiple needs", for matched pairs,
`x*_{i₁} + x*_{i₂} = λ*/αᵢ` (the equations of item 3 for groups of two connected activities),
for single activities, and for the equilibrium contacts `λ*` of these strategies; "Beyond model
problems: A more realistic example", for maximality as in item 3: "each unselected activity has
at least one connection with the selected activities" (the source assumes `V*` maximal).
Standard, and not stated in the cited source: the identity `λ* = xᵀ A^α x` of item 2 for a
general equilibrium, the equations of item 3 for general groups (the source writes them for
single activities and for matched pairs), and the uniform choice of item 3. -/
theorem nash_equilibria [DecidableEq ι] (α : ι → ℝ) (A : Matrix ι ι ℝ) (hα : ∀ j, 0 < α j)
    (hsymm : A.IsSymm) (h01 : ∀ j k, A j k = 0 ∨ A j k = 1) (hdiag : ∀ j, A j j = 1) :
    weightedConnectivity α A = (1 / 2 : ℝ) • (A * diagonal α + diagonal α * A) ∧
    (∀ x : StdSimplex ℝ ι,
      (IsNashEquilibrium α A x ↔ ∃ lam : ℝ,
        (∀ j, 0 < x.weights j → (weightedConnectivity α A *ᵥ x.weights) j = lam) ∧
          ∀ j, x.weights j = 0 → lam ≤ (weightedConnectivity α A *ᵥ x.weights) j) ∧
      ∀ lam : ℝ, (∀ j, 0 < x.weights j → (weightedConnectivity α A *ᵥ x.weights) j = lam) →
        (∀ j, x.weights j = 0 → lam ≤ (weightedConnectivity α A *ᵥ x.weights) j) →
        lam = ⇑x.weights ⬝ᵥ (weightedConnectivity α A *ᵥ ⇑x.weights)) ∧
    (∀ (m : ℕ) (V : Fin m → Finset ι) (c : Fin m → ℝ) (r : Fin m → ℕ),
      (∀ i i', i ≠ i' → ∀ j ∈ V i, ∀ k ∈ V i', A j k = 0) →
      (∀ i, ∀ j ∈ V i, #{k ∈ V i | k ≠ j ∧ A j k = 1} = r i) →
      (∀ i, ∀ j ∈ V i, α j = c i) →
      (∀ (x : ι → ℝ) (lam : ℝ), (∀ j, (∀ i, j ∉ V i) → x j = 0) → ∀ i, ∀ j ∈ V i,
        ((weightedConnectivity α A *ᵥ x) j = lam ↔
          x j + ∑ k ∈ V i with k ≠ j ∧ A j k = 1, x k = lam / c i)) ∧
      ∀ lam : ℝ, (∃ i, (V i).Nonempty) →
        1 / lam = ∑ i, ((V i).card : ℝ) / (c i * (r i + 1)) →
        (∃ x : ι → ℝ, (∀ j, (∀ i, j ∉ V i) → x j = 0) ∧
          ∀ i, ∀ j ∈ V i, x j = lam / (c i * (r i + 1)) ∧ 0 < x j ∧
            x j + ∑ k ∈ V i with k ≠ j ∧ A j k = 1, x k = lam / c i) ∧
        ∀ x : ι → ℝ, (∀ j, (∀ i, j ∉ V i) → x j = 0) → (∀ i, ∀ j ∈ V i, 0 < x j) →
          (∀ i, ∀ j ∈ V i, x j + ∑ k ∈ V i with k ≠ j ∧ A j k = 1, x k = lam / c i) →
          (∀ i, ∑ j ∈ V i, x j = lam * (V i).card / (c i * (r i + 1))) ∧
          (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧
          ((∀ j, (∀ i, j ∉ V i) → lam ≤ (weightedConnectivity α A *ᵥ x) j) →
            (∃ σ : StdSimplex ℝ ι, ⇑σ.weights = x ∧ IsNashEquilibrium α A σ) ∧
              x ⬝ᵥ (weightedConnectivity α A *ᵥ x) = lam ∧
              ∀ j, (∀ i, j ∉ V i) → ∃ i, ∃ k ∈ V i, A j k = 1)) ∧
    ∀ (V : Finset ι) (lam : ℝ), (∀ j ∈ V, ∀ k ∈ V, j ≠ k → A j k = 0) → V.Nonempty →
      1 / lam = ∑ j ∈ V, 1 / α j → ∀ x : ι → ℝ, (∀ j ∉ V, x j = 0) →
        ((∀ j ∈ V, (weightedConnectivity α A *ᵥ x) j = lam) ↔ ∀ j ∈ V, x j = lam / α j) ∧
        ((∀ j ∈ V, x j = lam / α j) → (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧
          ((∀ j ∉ V, lam ≤ (weightedConnectivity α A *ᵥ x) j) →
            (∃ σ : StdSimplex ℝ ι, ⇑σ.weights = x ∧ IsNashEquilibrium α A σ) ∧
              x ⬝ᵥ (weightedConnectivity α A *ᵥ x) = lam)) := by
  refine ⟨weightedConnectivity_eq_half_smul α A,
    fun x => ⟨isNashEquilibrium_iff α A x,
      fun lam hpos _ => eq_dotProduct_of_forall_pos α A x hpos⟩,
    fun m V c r hindep hreg hc => ⟨fun x lam hx0 i j hj => ?_, fun lam hne hlam =>
      ⟨exists_uniform hα hdiag hindep hreg hc (lam_pos hα hc hne hlam),
        fun x hx0 hxpos heq =>
          groups_conclusions hα hsymm h01 hdiag hindep hreg hc hne hlam hx0 hxpos heq⟩⟩,
    fun V lam hindep hne hlam x hx0 =>
      singletons_conclusions hα hsymm h01 hdiag hindep hne hlam hx0⟩
  have hci : c i ≠ 0 := (hc i j hj ▸ hα j).ne'
  rw [mulVec_apply_of_mem h01 hdiag hindep hc hx0 hj, eq_div_iff hci, mul_comm]

end Domains.Biology.Epidemiology.ActivityNetworkDistancingGame
