/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronSimplex
public import MathlibExt.Probability.MarkovChain.TwoStateTransition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Phase-variable genes under reversible mutation and selection

A very large clonal bacterial population carries `ℓ` phase-variable genes, each in one of two
states (for example OFF and ON). A genotype is a map `x : Fin ℓ → Fin 2`; the value `0` stands
for the first state and `1` for the second. In each generation gene `i` switches from the first
state to the second with probability `p i` and back with probability `q i`, independently of the
other genes, so genotype `x` becomes `y` with probability
`mutationMatrix p q x y = ∏ i, Tᵢ (x i) (y i)`, where `Tᵢ` is the matrix with rows
`(1 - p i, p i)` and `(q i, 1 - q i)` (the tensor product `T = T₁ ⊗ ⋯ ⊗ T_ℓ`). A population is
described by its genotype distribution `π`. Under mutation alone one generation is
`π ↦ π T` (`mutationStep`); with a fitness `γ y` for each genotype `y`, it is
`π ↦ π T I_γ / (γ · π T)` (`selectionStep`), where `I_γ` is the diagonal matrix of `γ`.

## Main definitions

* `mutationMatrix p q`: the switching matrix `T` of the `ℓ` genes.
* `mutationStep p q`: one generation of the pure mutation model, `π ↦ π T`.
* `selectionStep p q γ`: one generation of the mutation–selection model.

## Main result

* `stationary_distribution`: for `0 < p i < 1` and `0 < q i < 1`,
  1. under mutation alone, the distribution converges from every initial distribution to the
     product of the single-gene laws `(q i / (p i + q i), p i / (p i + q i))`;
  2. for every positive fitness vector `γ`, the mutation–selection model has exactly one
     stationary distribution, which has positive entries, and the distribution converges to it
     from every initial distribution;
  3. if `γ y = ∏ i, g i (y i)` with positive per-gene fitnesses `g i`, this stationary
     distribution is the product of single-gene laws whose first entries are given by an
     explicit formula, which reduces to `q i / (p i + q i)` when `g i 0 = g i 1`; and at
     `g i 0 = g i 1 = -1` the denominator of that formula is `0`.

One generation of the mutation–selection model is a step of normalized power iteration for the
matrix `T I_γ`, whose entries are positive. Convergence comes from
`MetaMathlibExt.Matrix.tendsto_of_eq_inv_sum_smul_vecMul`, and uniqueness of the stationary
distribution from `MetaMathlibExt.Matrix.IsSupportIrreducible.eq_of_vecMul_eq_smul`.
-/

@[expose] public section

open Filter Matrix Topology

namespace Domains.Biology.PopulationGenetics.PhaseVariation

variable {ℓ : ℕ}

-- The switching matrix of one gene, with rows `(1 - p, p)` and `(q, 1 - q)`: row and column `0`
-- are the first state, row and column `1` the second.
abbrev geneMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  MathlibExt.Probability.twoStateTransition p q

/-- **Mutation matrix of phase-variable genes.** For real numbers $p_i, q_i$, $i = 1, \dots,
\ell$, let

$$T_i = \begin{pmatrix} 1 - p_i & p_i\\ q_i & 1 - q_i\end{pmatrix},$$

with rows and columns indexed by the two states of gene $i$. The mutation matrix is the tensor
product $T = T_1 \otimes \cdots \otimes T_\ell$ on the $2^\ell$ genotypes
$x = (x_1, \dots, x_\ell)$, each $x_i$ one of the two states:

$$T(x, y) = \prod_{i=1}^{\ell} T_i(x_i, y_i).$$

When $0 < p_i, q_i < 1$, $T(x, y)$ is the probability that a bacterium of genotype $x$ has
genotype $y$ one generation later, each gene $i$ switching from its first state to its second
with probability $p_i$ and back with probability $q_i$, independently of the others.

Source: C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in
Bacteria: Modelling and Calibration", Bulletin of Mathematical Biology 81 (2019), 639–675,
numbering as in arXiv:1803.01767v2, eqs. (2.11)–(2.12), p. 8, where $T$ is the matrix of
transition probabilities of the mutation model under the independence assumption, with
$0 < p_i, q_i < 1$ (Assumption 2.2). -/
def mutationMatrix (p q : Fin ℓ → ℝ) : Matrix (Fin ℓ → Fin 2) (Fin ℓ → Fin 2) ℝ :=
  fun x y => ∏ i, geneMatrix (p i) (q i) (x i) (y i)

/-- **Pure mutation model.** For real numbers $p_i, q_i$ and a real vector $\pi$ indexed by the
$2^\ell$ genotypes, one generation of the mutation model sends $\pi$ to $\pi T$, where $T$ is the
mutation matrix (`mutationMatrix`):

$$(\pi T)(y) = \sum_x \pi(x)\, T(x, y).$$

When $\pi$ is the genotype distribution of the population and $0 < p_i, q_i < 1$, $\pi T$ is the
distribution one generation later.

Source: C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in
Bacteria: Modelling and Calibration", Bulletin of Mathematical Biology 81 (2019), 639–675,
numbering as in arXiv:1803.01767v2, eq. (2.8), p. 7, where the mutation model is
$\pi(n) = \pi(0) T^n$, so that $\pi(n) = \pi(n - 1) T$. -/
def mutationStep (p q : Fin ℓ → ℝ) (π : (Fin ℓ → Fin 2) → ℝ) : (Fin ℓ → Fin 2) → ℝ :=
  π ᵥ* mutationMatrix p q

/-- **Mutation–selection model.** For real numbers $p_i, q_i$, a real fitness vector $\gamma$
indexed by the $2^\ell$ genotypes, and a real vector $\pi$ indexed by the genotypes, one
generation of the mutation–selection model sends $\pi$ to

$$\frac{\pi T I_\gamma}{\gamma \cdot \pi T}, \qquad\text{that is,}\qquad
y \mapsto \frac{(\pi T)(y)\, \gamma(y)}{\sum_z \gamma(z)\, (\pi T)(z)},$$

where $T$ is the mutation matrix (`mutationMatrix`) and $I_\gamma = \mathrm{diag}(\gamma)$ (with
a quotient by $0$ read as $0$). Mutation acts first, then each genotype is reweighted by its
fitness and the result is normalized. When $\pi$ is the genotype distribution of the population,
$0 < p_i, q_i < 1$ and every $\gamma(y) > 0$, the image is the distribution one generation later.

Source: C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in
Bacteria: Modelling and Calibration", Bulletin of Mathematical Biology 81 (2019), 639–675,
numbering as in arXiv:1803.01767v2, eq. (2.19), p. 9, and the definition of the
mutation–selection model, p. 10, which takes every $\gamma(y) \ge 1$. -/
noncomputable def selectionStep (p q : Fin ℓ → ℝ) (γ π : (Fin ℓ → Fin 2) → ℝ) :
    (Fin ℓ → Fin 2) → ℝ :=
  fun y => (π ᵥ* mutationMatrix p q) y * γ y / ∑ z, γ z * (π ᵥ* mutationMatrix p q) z

-- The denominator `(1 - q) Δ + g₁ (p + q) + √((g₁ p + g₂ q)² + 2 (g₁ p - g₂ q) Δ + Δ²)`,
-- `Δ = g₂ - g₁`, of the single-gene stationary frequency.
noncomputable def stationaryDenom (p q g₁ g₂ : ℝ) : ℝ :=
  (1 - q) * (g₂ - g₁) + g₁ * (p + q) +
    √((g₁ * p + g₂ * q) ^ 2 + 2 * (g₁ * p - g₂ * q) * (g₂ - g₁) + (g₂ - g₁) ^ 2)

-- The single-gene stationary frequency `2 g₁ q / stationaryDenom p q g₁ g₂` of the first state,
-- for switching probabilities `p`, `q` and fitnesses `g₁`, `g₂` of the two states.
noncomputable def stationaryFreq (p q g₁ g₂ : ℝ) : ℝ :=
  2 * g₁ * q / stationaryDenom p q g₁ g₂

-- The product law of `ℓ` genes whose first state has probability `x i` at gene `i`.
def productLaw (x : Fin ℓ → ℝ) : (Fin ℓ → Fin 2) → ℝ :=
  fun y => ∏ i, if y i = 0 then x i else 1 - x i

/-! ### The switching matrices -/

private theorem geneMatrix_pos {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (a b : Fin 2) : 0 < geneMatrix p q a b := by
  fin_cases a <;> fin_cases b <;> simp [MathlibExt.Probability.twoStateTransition] <;>
    linarith [hp.1, hp.2, hq.1, hq.2]

private theorem sum_geneMatrix (p q : ℝ) (a : Fin 2) : ∑ b, geneMatrix p q a b = 1 := by
  fin_cases a <;> simp [MathlibExt.Probability.twoStateTransition, Fin.sum_univ_two]

private theorem mutationMatrix_pos {p q : Fin ℓ → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) (x y : Fin ℓ → Fin 2) : 0 < mutationMatrix p q x y :=
  Finset.prod_pos fun i _ => geneMatrix_pos (hp i) (hq i) _ _

private theorem sum_mutationMatrix (p q : Fin ℓ → ℝ) (x : Fin ℓ → Fin 2) :
    ∑ y, mutationMatrix p q x y = 1 := by
  have h : ∏ i, ∑ b : Fin 2, geneMatrix (p i) (q i) (x i) b = 1 := by
    simp only [sum_geneMatrix, Finset.prod_const_one]
  rw [Fintype.prod_sum] at h
  exact h

/-! ### The two models as normalized power iteration -/

private theorem selectionStep_eq (p q : Fin ℓ → ℝ) (γ π : (Fin ℓ → Fin 2) → ℝ) :
    selectionStep p q γ π = (∑ k, (π ᵥ* (mutationMatrix p q * Matrix.diagonal γ)) k)⁻¹ •
      (π ᵥ* (mutationMatrix p q * Matrix.diagonal γ)) := by
  funext y
  simp only [selectionStep, Pi.smul_apply, smul_eq_mul, ← Matrix.vecMul_vecMul,
    Matrix.vecMul_diagonal]
  rw [div_eq_inv_mul]
  congr 2
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

private theorem mutationStep_prob {p q : Fin ℓ → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) {π : (Fin ℓ → Fin 2) → ℝ} (h0 : ∀ x, 0 ≤ π x)
    (h1 : ∑ x, π x = 1) : (∀ y, 0 ≤ mutationStep p q π y) ∧ ∑ y, mutationStep p q π y = 1 := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ =>
    mul_nonneg (h0 x) (mutationMatrix_pos hp hq x y).le, ?_⟩
  simp only [mutationStep, Matrix.vecMul_apply_eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_mutationMatrix, mul_one, h1]

-- With fitness `1` the mutation–selection model is the mutation model.
private theorem selectionStep_one {p q : Fin ℓ → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) {π : (Fin ℓ → Fin 2) → ℝ} (h0 : ∀ x, 0 ≤ π x)
    (h1 : ∑ x, π x = 1) : selectionStep p q (fun _ => 1) π = mutationStep p q π := by
  funext y
  have h := (mutationStep_prob hp hq h0 h1).2
  simp only [mutationStep] at h
  simp only [selectionStep, mutationStep, mul_one, one_mul, h, div_one]

private theorem iterate_mutationStep {p q : Fin ℓ → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) {π : (Fin ℓ → Fin 2) → ℝ} (h0 : ∀ x, 0 ≤ π x)
    (h1 : ∑ x, π x = 1) (n : ℕ) :
    (mutationStep p q)^[n] π = (selectionStep p q (fun _ => 1))^[n] π ∧
      (∀ y, 0 ≤ (mutationStep p q)^[n] π y) ∧ ∑ y, (mutationStep p q)^[n] π y = 1 := by
  induction n with
  | zero => exact ⟨rfl, h0, h1⟩
  | succ n ih =>
    obtain ⟨heq, hn0, hn1⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← heq,
      selectionStep_one hp hq hn0 hn1]
    exact ⟨rfl, mutationStep_prob hp hq hn0 hn1⟩

/-! ### One gene -/

-- The stationary frequency of one gene lies in `(0, 1)` and solves the fixed-point equation
-- `x λ = g₁ a`, with `a = x (1 - p) + (1 - x) q` the frequency of the first state after
-- switching and `λ = g₁ a + g₂ (1 - a)` the mean fitness.
private theorem stationaryFreq_spec {p q g₁ g₂ : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    0 < stationaryFreq p q g₁ g₂ ∧ stationaryFreq p q g₁ g₂ < 1 ∧
      stationaryFreq p q g₁ g₂ *
          (g₁ * (stationaryFreq p q g₁ g₂ * (1 - p) + (1 - stationaryFreq p q g₁ g₂) * q) +
            g₂ * (stationaryFreq p q g₁ g₂ * p + (1 - stationaryFreq p q g₁ g₂) * (1 - q))) =
        g₁ * (stationaryFreq p q g₁ g₂ * (1 - p) + (1 - stationaryFreq p q g₁ g₂) * q) := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  set Δ := g₂ - g₁ with hΔ
  set B := (1 - q) * Δ + g₁ * (p + q) with hB
  set D := (g₁ * p + g₂ * q) ^ 2 + 2 * (g₁ * p - g₂ * q) * Δ + Δ ^ 2 with hDdef
  set s := √D with hs
  have hD : D = B ^ 2 - 4 * (1 - p - q) * Δ * g₁ * q := by rw [hDdef, hB, hΔ]; ring
  have hDpos : 0 < D := by
    have : D = (g₁ * p - g₂ * q + Δ) ^ 2 + 4 * g₁ * g₂ * p * q := by rw [hDdef]; ring
    rw [this]
    have : 0 < 4 * g₁ * g₂ * p * q := by positivity
    nlinarith [sq_nonneg (g₁ * p - g₂ * q + Δ)]
  have hs2 : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hspos : 0 < s := Real.sqrt_pos.2 hDpos
  have hden_eq : stationaryDenom p q g₁ g₂ = B + s := rfl
  have hfreq : stationaryFreq p q g₁ g₂ = 2 * g₁ * q / (B + s) := by
    rw [stationaryFreq, hden_eq]
  -- the denominator is positive
  have hden : 0 < B + s := by
    by_cases hB0 : 0 < B
    · linarith
    have hB0 := not_lt.1 hB0
    have hΔneg : Δ < 0 := by
      by_contra h
      have h := not_lt.1 h
      have : 0 ≤ (1 - q) * Δ := mul_nonneg (by linarith) h
      have : 0 < g₁ * (p + q) := by positivity
      linarith
    have hr : 0 < 1 - p - q := by
      have e : B = (1 - q) * g₂ + g₁ * (p + 2 * q - 1) := by rw [hB, hΔ]; ring
      have h1 : 0 < (1 - q) * g₂ := mul_pos (by linarith) hg₂
      by_contra h
      have h := not_lt.1 h
      have h2 : 0 < g₁ * (p + 2 * q - 1) := mul_pos hg₁ (by linarith)
      linarith
    have hlt : -B < s := by
      rw [hs, Real.lt_sqrt (by linarith)]
      have : 0 < -(4 * (1 - p - q) * Δ * g₁ * q) := by
        have : (1 - p - q) * Δ < 0 := mul_neg_of_pos_of_neg hr hΔneg
        nlinarith [mul_pos hg₁ hq0]
      nlinarith
    linarith
  set x := stationaryFreq p q g₁ g₂ with hx
  have hxden : x * (B + s) = 2 * g₁ * q := by
    rw [hfreq, div_mul_cancel₀ _ hden.ne']
  -- `x` solves the quadratic `-(1 - p - q) Δ x² + B x - g₁ q = 0`
  have hquad : -(1 - p - q) * Δ * x ^ 2 + B * x - g₁ * q = 0 := by
    have h : (-(1 - p - q) * Δ * x ^ 2 + B * x - g₁ * q) * (B + s) ^ 2 = 0 := by
      linear_combination (-(1 - p - q) * Δ * (x * (B + s) + 2 * g₁ * q) + B * (B + s)) * hxden -
        g₁ * q * hD - g₁ * q * hs2
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 hden.ne')
  refine ⟨?_, ?_, ?_⟩
  · rw [hfreq]; positivity
  · rw [hfreq, div_lt_one hden]
    by_cases hc : 2 * g₁ * q - B ≤ 0
    · linarith
    have hc := not_le.1 hc
    have hlt : 2 * g₁ * q - B < s := by
      rw [hs, Real.lt_sqrt hc.le]
      have : (2 * g₁ * q - B) ^ 2 = D - 4 * g₁ * q * (p * g₂) := by rw [hD, hB, hΔ]; ring
      rw [this]
      have : 0 < 4 * g₁ * q * (p * g₂) := by positivity
      linarith
    linarith
  · rw [hB, hΔ] at hquad
    linear_combination hquad

/-! ### The product law -/

private theorem sum_productLaw (x : Fin ℓ → ℝ) : ∑ y, productLaw x y = 1 := by
  have h : ∏ i, ∑ b : Fin 2, (if b = 0 then x i else 1 - x i) = 1 := by
    simp [Fin.sum_univ_two]
  rw [Fintype.prod_sum] at h
  exact h

-- A product of single-gene fixed points is fixed by the mutation–selection model with
-- multiplicative fitness.
private theorem selectionStep_productLaw {p q : Fin ℓ → ℝ} {g : Fin ℓ → Fin 2 → ℝ}
    {x : Fin ℓ → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ i, 0 < q i ∧ q i < 1)
    (hg : ∀ i j, 0 < g i j) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (hfix : ∀ i, x i * (g i 0 * (x i * (1 - p i) + (1 - x i) * q i) +
        g i 1 * (x i * p i + (1 - x i) * (1 - q i))) =
      g i 0 * (x i * (1 - p i) + (1 - x i) * q i)) :
    selectionStep p q (fun y => ∏ i, g i (y i)) (productLaw x) = productLaw x := by
  -- the mean fitness `lam i` of gene `i`
  set lam : Fin ℓ → ℝ := fun i => g i 0 * (x i * (1 - p i) + (1 - x i) * q i) +
    g i 1 * (x i * p i + (1 - x i) * (1 - q i)) with hlam
  have hlampos : ∀ i, 0 < lam i := fun i => by
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨hp0, hp1⟩ := hp i
    obtain ⟨hq0, hq1⟩ := hq i
    have h1 : 0 < x i * (1 - p i) + (1 - x i) * q i := by
      have : 0 < x i * (1 - p i) := mul_pos hx0 (by linarith)
      have : 0 < (1 - x i) * q i := mul_pos (by linarith) hq0
      linarith
    have h2 : 0 < x i * p i + (1 - x i) * (1 - q i) := by
      have : 0 < x i * p i := mul_pos hx0 hp0
      have : 0 < (1 - x i) * (1 - q i) := mul_pos (by linarith) (by linarith)
      linarith
    simp only [hlam]
    have := mul_pos (hg i 0) h1
    have := mul_pos (hg i 1) h2
    linarith
  -- the single-gene eigenvector equation
  have hgene : ∀ i (b : Fin 2), ∑ a : Fin 2, (if a = 0 then x i else 1 - x i) *
      geneMatrix (p i) (q i) a b * g i b = lam i * (if b = 0 then x i else 1 - x i) := by
    intro i b
    have h := hfix i
    fin_cases b
    · simp [Fin.sum_univ_two, MathlibExt.Probability.twoStateTransition, hlam]
      linear_combination -h
    · simp [Fin.sum_univ_two, MathlibExt.Probability.twoStateTransition, hlam]
      linear_combination h
  -- the image of the product law before normalization
  have hnum : ∀ y, (productLaw x ᵥ* mutationMatrix p q) y * ∏ i, g i (y i) =
      (∏ i, lam i) * productLaw x y := by
    intro y
    have h1 : (∏ i, lam i) * productLaw x y = ∏ i, ∑ a : Fin 2,
        (if a = 0 then x i else 1 - x i) * geneMatrix (p i) (q i) a (y i) * g i (y i) := by
      simp only [hgene, productLaw, Finset.prod_mul_distrib]
    rw [h1, Fintype.prod_sum, Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [productLaw, mutationMatrix, ← Finset.prod_mul_distrib]
  have hlamprod : 0 < ∏ i, lam i := Finset.prod_pos fun i _ => hlampos i
  have hden : ∑ z, (∏ i, g i (z i)) * (productLaw x ᵥ* mutationMatrix p q) z = ∏ i, lam i := by
    rw [Finset.sum_congr rfl fun z _ => by rw [mul_comm, hnum z], ← Finset.mul_sum,
      sum_productLaw, mul_one]
  funext y
  simp only [selectionStep]
  rw [hnum y, hden]
  field_simp

/-- **Stationary distribution of the reversible mutation–selection model for phase-variable genes.**
Let $0 < p_i, q_i < 1$ for $i = 1, \dots, \ell$, let $T$ be the mutation matrix on the $2^\ell$
genotypes (`mutationMatrix`), and call a real vector $\pi$ indexed by the genotypes a
distribution if its entries are nonnegative and sum to one.

1. *Mutation only.* From every initial distribution $\pi(0)$, the iterates
    $\pi(n) = \pi(n - 1) T$ (`mutationStep`) converge as $n \to \infty$ to the product
    $\pi^\infty = \pi^\infty_1 \otimes \cdots \otimes \pi^\infty_\ell$ of the single-gene laws
    $\pi^\infty_i = (q_i/(p_i + q_i),\ p_i/(p_i + q_i))$, that is,
    $\pi^\infty(y) = \prod_i \pi^\infty_i(y_i)$.
2. *Mutation and selection.* Let $\gamma$ be a fitness vector with every $\gamma(y) > 0$. The
    mutation–selection model $\pi_{\mathrm{sel}}(n) = \pi_{\mathrm{sel}}(n-1) T I_\gamma /
    (\gamma \cdot \pi_{\mathrm{sel}}(n-1) T)$ (`selectionStep`) has a stationary distribution
    $\pi^\infty_{\mathrm{sel}}$ with positive entries, it is the only stationary distribution,
    and $\pi_{\mathrm{sel}}(n)$ converges to it from every initial distribution. In particular
    the limit exists for every initial distribution and does not depend on it.
3. *Multiplicative fitness.* Let $\gamma(y) = \prod_i \gamma_i(y_i)$, where
    $\gamma_i = (\gamma_i^1, \gamma_i^2)$ gives the fitness $\gamma_i^1 > 0$ of gene $i$ in its
    first state and $\gamma_i^2 > 0$ in its second
    ($\gamma = \gamma_1 \otimes \cdots \otimes \gamma_\ell$), and put
    $\Delta\gamma_i = \gamma_i^2 - \gamma_i^1$ and

    $$\pi^{\infty,1}_{\mathrm{sel},i} = \frac{2\gamma_i^1 q_i}{(1-q_i)\Delta\gamma_i +
    \gamma_i^1(p_i+q_i) + \sqrt{(\gamma_i^1p_i + \gamma_i^2q_i)^2 +
    2(\gamma_i^1p_i - \gamma_i^2q_i)\Delta\gamma_i + (\Delta\gamma_i)^2}}$$

    (`stationaryFreq`) and $\pi^{\infty,2}_{\mathrm{sel},i} = 1 - \pi^{\infty,1}_{\mathrm{sel},i}$.
    Then $0 < \pi^{\infty,1}_{\mathrm{sel},i} < 1$, and the product
    $\pi^\infty_{\mathrm{sel}} = \pi^\infty_{\mathrm{sel},1} \otimes \cdots \otimes
    \pi^\infty_{\mathrm{sel},\ell}$ of the single-gene laws
    $\pi^\infty_{\mathrm{sel},i} = (\pi^{\infty,1}_{\mathrm{sel},i},
    \pi^{\infty,2}_{\mathrm{sel},i})$ is a distribution, stationary for the
    mutation–selection model, and the limit of $\pi_{\mathrm{sel}}(n)$ from every initial
    distribution.
4. *Equal fitness.* If $\gamma_i^1 = \gamma_i^2 > 0$, then
    $\pi^{\infty,1}_{\mathrm{sel},i} = q_i/(p_i + q_i)$, the mutation-only value.
5. *Negative fitness.* For $\gamma_i^1 = \gamma_i^2 = -1$ the denominator of
    $\pi^{\infty,1}_{\mathrm{sel},i}$ is $-(p_i + q_i) + \sqrt{(p_i + q_i)^2} = 0$.

Source's version: Bayliss et al. take every $\gamma(y) \ge 1$, and every
$\gamma_i^1, \gamma_i^2 \ge 1$ with $\min(\gamma_i^1, \gamma_i^2) = 1$ (p. 10). They state that the
limit in item 2 exists for every initial distribution (Proposition 2.2), and prove that it does not
depend on the initial distribution under the extra hypothesis that some number of steps of the
model contracts the $\ell^1$ distance between distributions by a factor $c < 1$
(Proposition 2.3). Here the limit never depends on the initial distribution, and the stationary
distribution is unique, for every positive fitness vector. In item 3 they show that the product
is stationary (Proposition 2.4), the single-gene first entry being the unique root in $(0, 1)$ of
a quadratic equation (Lemma A.1); that the product is the limit from every initial distribution,
and items 4 and 5, are derived here.

Source: C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in
Bacteria: Modelling and Calibration", Bulletin of Mathematical Biology 81 (2019), 639–675,
numbering as in arXiv:1803.01767v2: Assumptions 2.2 and 2.3 (pp. 8 and 11), Propositions 2.1–2.3
(p. 12), Proposition 2.4 (p. 13), and Lemma A.1 with the proof of Proposition 2.4 (Appendix A,
pp. 34–35). -/
theorem stationary_distribution {p q : Fin ℓ → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) :
    (∀ π₀ : (Fin ℓ → Fin 2) → ℝ, (∀ x, 0 ≤ π₀ x) → ∑ x, π₀ x = 1 →
      Tendsto (fun n => (mutationStep p q)^[n] π₀) atTop
        (𝓝 fun y => ∏ i, if y i = 0 then q i / (p i + q i) else p i / (p i + q i))) ∧
    (∀ γ : (Fin ℓ → Fin 2) → ℝ, (∀ y, 0 < γ y) →
      ∃ πsel : (Fin ℓ → Fin 2) → ℝ, (∀ y, 0 < πsel y) ∧ ∑ y, πsel y = 1 ∧
        selectionStep p q γ πsel = πsel ∧
        (∀ π : (Fin ℓ → Fin 2) → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 →
          selectionStep p q γ π = π → π = πsel) ∧
        ∀ π₀ : (Fin ℓ → Fin 2) → ℝ, (∀ x, 0 ≤ π₀ x) → ∑ x, π₀ x = 1 →
          Tendsto (fun n => (selectionStep p q γ)^[n] π₀) atTop (𝓝 πsel)) ∧
    (∀ g : Fin ℓ → Fin 2 → ℝ, (∀ i j, 0 < g i j) →
      (∀ i, 0 < stationaryFreq (p i) (q i) (g i 0) (g i 1) ∧
        stationaryFreq (p i) (q i) (g i 0) (g i 1) < 1) ∧
      (∀ y, 0 ≤ productLaw (fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) y) ∧
      ∑ y, productLaw (fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) y = 1 ∧
      selectionStep p q (fun y => ∏ i, g i (y i))
          (productLaw fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) =
        productLaw (fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) ∧
      ∀ π₀ : (Fin ℓ → Fin 2) → ℝ, (∀ x, 0 ≤ π₀ x) → ∑ x, π₀ x = 1 →
        Tendsto (fun n => (selectionStep p q (fun y => ∏ i, g i (y i)))^[n] π₀) atTop
          (𝓝 (productLaw fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)))) ∧
    (∀ (i : Fin ℓ) (c : ℝ), 0 < c → stationaryFreq (p i) (q i) c c = q i / (p i + q i)) ∧
    ∀ i : Fin ℓ, stationaryDenom (p i) (q i) (-1) (-1) = 0 := by
  -- item 2, from normalized power iteration
  have hsel : ∀ γ : (Fin ℓ → Fin 2) → ℝ, (∀ y, 0 < γ y) →
      ∃ πsel : (Fin ℓ → Fin 2) → ℝ, (∀ y, 0 < πsel y) ∧ ∑ y, πsel y = 1 ∧
        selectionStep p q γ πsel = πsel ∧
        (∀ π : (Fin ℓ → Fin 2) → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 →
          selectionStep p q γ π = π → π = πsel) ∧
        ∀ π₀ : (Fin ℓ → Fin 2) → ℝ, (∀ x, 0 ≤ π₀ x) → ∑ x, π₀ x = 1 →
          Tendsto (fun n => (selectionStep p q γ)^[n] π₀) atTop (𝓝 πsel) := by
    intro γ hγ
    set W := mutationMatrix p q * Matrix.diagonal γ with hWdef
    have hpos : ∀ x y, 0 < W x y := fun x y => by
      rw [hWdef, Matrix.mul_diagonal]
      exact mul_pos (mutationMatrix_pos hp hq x y) (hγ y)
    have hirr : MetaMathlibExt.Matrix.IsSupportIrreducible W :=
      .of_forall_ne_zero fun i j _ => (hpos i j).ne'
    obtain ⟨r, u, -, hu, -, -, huW⟩ := hirr.exists_perron fun i j _ => (hpos i j).le
    -- the total `∑ₖ (π W)ₖ` of a distribution `π` is positive
    have htot : ∀ π : (Fin ℓ → Fin 2) → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 →
        0 < ∑ k, (π ᵥ* W) k := by
      intro π h0 h1
      obtain ⟨y₀, hy₀⟩ : ∃ y, π y ≠ 0 := by
        by_contra h
        simp only [ne_eq, not_exists, not_not] at h
        simp [h] at h1
      refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
      rw [Matrix.vecMul_apply_eq_sum]
      exact Finset.sum_pos' (fun y _ => mul_nonneg (h0 y) (hpos y k).le)
        ⟨y₀, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (h0 y₀) (Ne.symm hy₀)) (hpos y₀ k)⟩
    have hsu : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
    set πsel := (∑ i, u i)⁻¹ • u with hπsel
    have hπpos : ∀ y, 0 < πsel y := fun y => by
      simp only [hπsel, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.2 hsu) (hu y)
    have hπ1 : ∑ y, πsel y = 1 := by
      simp only [hπsel, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_cancel₀ hsu.ne']
    have hπW : πsel ᵥ* W = r • πsel := by
      rw [hπsel, Matrix.smul_vecMul, huW, smul_comm]
    have hr : 0 < r := by
      have h := htot πsel (fun y => (hπpos y).le) hπ1
      simp only [hπW, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ1, mul_one] at h
      exact h
    have hfix : selectionStep p q γ πsel = πsel := by
      rw [selectionStep_eq, ← hWdef, hπW]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ1, mul_one]
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    refine ⟨πsel, hπpos, hπ1, hfix, fun π h0 h1 hπ => ?_, fun π₀ h0 h1 => ?_⟩
    · -- a stationary distribution is a left eigenvector of `W`
      have hμ := htot π h0 h1
      have hπ' := hπ
      rw [selectionStep_eq, ← hWdef] at hπ'
      have hπW' : π ᵥ* W = (∑ k, (π ᵥ* W) k) • π := by
        calc π ᵥ* W = (∑ k, (π ᵥ* W) k) • ((∑ k, (π ᵥ* W) k)⁻¹ • (π ᵥ* W)) := by
              rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
          _ = (∑ k, (π ᵥ* W) k) • π := by rw [hπ']
      exact (hirr.eq_of_vecMul_eq_smul (fun i j _ => (hpos i j).le) hu huW h0 h1 hπW').2
    · have hx : ∀ n, (selectionStep p q γ)^[n + 1] π₀ =
          (∑ k, ((selectionStep p q γ)^[n] π₀ ᵥ* W) k)⁻¹ • ((selectionStep p q γ)^[n] π₀ ᵥ* W) :=
        fun n => by rw [Function.iterate_succ_apply', selectionStep_eq, ← hWdef]
      exact MetaMathlibExt.Matrix.tendsto_of_eq_inv_sum_smul_vecMul hpos hu huW hx h0 h1
  -- item 4
  have hequal : ∀ (i : Fin ℓ) (c : ℝ), 0 < c →
      stationaryFreq (p i) (q i) c c = q i / (p i + q i) := by
    intro i c hc
    have hpq : 0 < p i + q i := by linarith [(hp i).1, (hq i).1]
    have hsqrt : √((c * p i + c * q i) ^ 2 + 2 * (c * p i - c * q i) * (c - c) + (c - c) ^ 2) =
        c * (p i + q i) := by
      rw [show (c * p i + c * q i) ^ 2 + 2 * (c * p i - c * q i) * (c - c) + (c - c) ^ 2 =
        (c * (p i + q i)) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [stationaryFreq, stationaryDenom, hsqrt,
      show (1 - q i) * (c - c) + c * (p i + q i) + c * (p i + q i) = 2 * c * (p i + q i) by ring,
      div_eq_div_iff (by positivity) hpq.ne']
    ring
  -- item 3
  have hmult : ∀ g : Fin ℓ → Fin 2 → ℝ, (∀ i j, 0 < g i j) →
      (∀ i, 0 < stationaryFreq (p i) (q i) (g i 0) (g i 1) ∧
        stationaryFreq (p i) (q i) (g i 0) (g i 1) < 1) ∧
      (∀ y, 0 ≤ productLaw (fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) y) ∧
      ∑ y, productLaw (fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) y = 1 ∧
      selectionStep p q (fun y => ∏ i, g i (y i))
          (productLaw fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) =
        productLaw (fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1)) ∧
      ∀ π₀ : (Fin ℓ → Fin 2) → ℝ, (∀ x, 0 ≤ π₀ x) → ∑ x, π₀ x = 1 →
        Tendsto (fun n => (selectionStep p q (fun y => ∏ i, g i (y i)))^[n] π₀) atTop
          (𝓝 (productLaw fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1))) := by
    intro g hg
    set x : Fin ℓ → ℝ := fun i => stationaryFreq (p i) (q i) (g i 0) (g i 1) with hxdef
    have hspec := fun i => stationaryFreq_spec (hp i) (hq i) (hg i 0) (hg i 1)
    have hx : ∀ i, 0 < x i ∧ x i < 1 := fun i => ⟨(hspec i).1, (hspec i).2.1⟩
    have hfix := selectionStep_productLaw hp hq hg hx fun i => (hspec i).2.2
    have hnonneg : ∀ y, 0 ≤ productLaw x y := fun y =>
      Finset.prod_nonneg fun i _ => by
        split_ifs
        · exact (hx i).1.le
        · linarith [(hx i).2]
    obtain ⟨πsel, -, -, -, hπuniq, hπconv⟩ := hsel (fun y => ∏ i, g i (y i))
      fun y => Finset.prod_pos fun i _ => hg i (y i)
    have hπ : productLaw x = πsel := hπuniq _ hnonneg (sum_productLaw x) hfix
    refine ⟨hx, hnonneg, sum_productLaw x, hfix, fun π₀ h0 h1 => ?_⟩
    rw [hπ]
    exact hπconv π₀ h0 h1
  refine ⟨fun π₀ h0 h1 => ?_, hsel, hmult, hequal, fun i => ?_⟩
  · -- item 1: the case of fitness `1`
    obtain ⟨-, -, -, -, hconv⟩ := hmult (fun _ _ => 1) fun _ _ => one_pos
    have hlim : productLaw (fun i => stationaryFreq (p i) (q i) 1 1) =
        fun y => ∏ i, if y i = 0 then q i / (p i + q i) else p i / (p i + q i) := by
      funext y
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpq : 0 < p i + q i := by linarith [(hp i).1, (hq i).1]
      dsimp only
      rw [hequal i 1 one_pos]
      split_ifs
      · rfl
      · rw [eq_div_iff hpq.ne']
        field_simp
        ring
    have h := hconv π₀ h0 h1
    simp only [Finset.prod_const_one] at h
    rw [hlim] at h
    refine h.congr fun n => ?_
    exact ((iterate_mutationStep hp hq h0 h1 n).1).symm
  · -- item 5
    have hpq : 0 ≤ p i + q i := by linarith [(hp i).1, (hq i).1]
    rw [stationaryDenom]
    rw [show ((-1) * p i + (-1) * q i) ^ 2 + 2 * ((-1) * p i - (-1) * q i) * ((-1) - (-1)) +
      ((-1) - (-1)) ^ 2 = (p i + q i) ^ 2 by ring, Real.sqrt_sq hpq]
    ring

end Domains.Biology.PopulationGenetics.PhaseVariation
