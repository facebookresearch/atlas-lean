/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import MathlibExt.GameTheory.EvolutionaryGame
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Evolutionarily stable patch-selection strategies under environmental noise

A population spreads over the patches `i : ι` of a landscape; patch `i` has the intrinsic growth
rate `μ i` and the strength of intraspecific competition `κ i > 0`, and the patch noise has the
covariance matrix `σ` (the source's `Σ`). A patch-selection strategy is a probability vector `α`,
the fraction of time spent in each patch. A strategy `α` persists when its stochastic growth rate
`α · (μ - σ α / 2)` is positive, and the invasion rate `I(α, β)` of a rare strategy `β` into a
resident `α` is then `β · (μ - σ β / 2) - ⟨α, β⟩_κ / ⟨α, α⟩_κ · α · (μ - σ α / 2)`. An
evolutionarily stable strategy (ESS) persists and has `I(α, β) < 0` for every other strategy `β`.
Evans, Hening and Schreiber characterize the ESSs when `σ` is positive definite and some strategy
persists: the equations on the support of a mixed ESS, the inequalities for a pure ESS, and the
existence of a mixed ESS in two-patch landscapes.

## Main definitions

* `NoisyPatchModel ι`: the growth rates `μ`, competition strengths `κ` and noise covariance `σ`.
* `NoisyPatchModel.invasionRate`: the invasion rate `I(α, β)`.
* `NoisyPatchModel.IsESS`: evolutionarily stable patch-selection strategies.

## Main results

* `NoisyPatchModel.isESS_characterization`: the theorem, for `κ > 0`, positive definite `σ` and a
  landscape where some strategy persists: an ESS satisfies the source's equations at every patch
  it uses, a strategy that satisfies them at every patch is an ESS, the characterization of pure
  ESSs, and the existence of a mixed ESS in a two-patch landscape.
* `exists_isESS_pos_weight_on_sink_patch`: a two-patch landscape with an ESS that uses a sink patch,
  a patch with a negative growth rate.

## Implementation notes

For a persistent resident `α`, `β ↦ I(α, β)` is a quadratic function with the Hessian `-σ`, and
`I(α, α) = 0`. Write `g α i = μ i - (σ α) i - κ i α i (α · (μ - σ α / 2)) / ⟨α, α⟩_κ` for its
partial derivatives at `β = α`; then `∑ i, α i g α i = -(α · σ α) / 2`, and the source's
equation (5.1) at patch `i` says `g α i = -(α · σ α) / 2`. With `σ` symmetric, the exact expansion
`I(α, α + d) = ∑ i, g α i d i - (d · σ d) / 2` gives the whole theorem: a strategy `α` is an ESS if
and only if `g α j ≤ -(α · σ α) / 2` at every patch `j`, the first-order conditions for `α` to
maximize `β ↦ I(α, β)` over the simplex. These conditions are necessary, by moving from `α` towards
a vertex `e_j` of the simplex, and sufficient because `σ` is positive definite; the persistence of
`α` follows from them, because a resident that does not persist is invaded by any strategy that
persists. On the patches that `α` uses the conditions are equalities, which is (5.1); at a pure
strategy `e_i` they are the inequalities of the pure case. In a two-patch landscape the function
`t ↦ g α_t b - g α_t a` along the edge `α_t = (1 - t) e_a + t e_b` changes sign under the source's
inequalities (5.3), and a zero of it is a mixed ESS.

The source states the pure case with strict inequalities,
`μ j - σ j j / 2 < -σ j j / 2 + σ i j - σ i i / 2`. Their "if" direction holds, but the "only if"
direction fails when equality holds: with two patches, `μ = (1, -1/2)`, `κ = (1, 1)` and `σ` the
identity, using only the first patch is an ESS, as the tests check. `isESS_characterization` states
the pure case with `≤`.

The source defines an ESS by `I(α, β) < 0` for every strategy `β ≠ α`, with
`I(α, β) = β · (μ - σ β / 2)` when the resident does not persist (Proposition 3.1, (3.5)); when
some strategy persists this is the same notion (`isESS_iff_forall_invasionRate_neg`). Read with
`I(s, t)` as the payoff of `t` against `s`, main's
`MathlibExt.GameTheory.EvolutionaryGame.IsEvolutionarilyStable` differs in two ways: it also accepts
a strategy `β` with `I(α, β) = I(α, α)` that the second condition of Maynard Smith rules out, where
the source asks for a strict inequality, and it does not ask the resident to persist. When `κ > 0`,
`σ` is positive definite and some strategy persists, the two notions agree
(`isESS_iff_isEvolutionarilyStable`): the strict concavity of `β ↦ I(α, β)` rules out the tie.
`MathlibExt.Biology.Dynamics.Replicator.IsESS` is a condition on matrix games.

Strategies are the library's mixed strategies, `MathlibExt.Biology.Dynamics.AsymmetricESS.IsMixed`.
`NoisyPatchModel.stochasticGrowthRate`, the stochastic growth rate `α · (μ - σ α / 2)`, and
`NoisyPatchModel.competitionInner`, the inner product `⟨α, β⟩_κ = ∑ i, κ i α i β i`, are
undocumented parts of the statements (Evans, Hening and Schreiber, Section 2 and
Proposition 2.3). Supporting public lemmas: `NoisyPatchModel.isESS_iff_forall_invasionRate_neg`
and `NoisyPatchModel.isESS_iff_isEvolutionarilyStable`.

## References

* S. N. Evans, A. Hening and S. J. Schreiber, *Protected polymorphisms and evolutionary stability
  of patch-selection strategies in stochastic environments*, J. Math. Biol. 71(2) (2015) 325–359,
  <https://doi.org/10.1007/s00285-014-0824-5>; numbering of arXiv:1404.6759v2 (the version read):
  Sections 2, 3 and 5, Proposition 3.1 and Theorem 5.1.
-/

@[expose] public section

open Matrix Finset MathlibExt.Biology.Dynamics.AsymmetricESS
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (add_smul_sub_mem_simplex)

namespace Domains.Biology.Ecology.NoisyPatchSelection

/-- **Patch landscape with environmental noise.** Patches $i \in \iota$ with intrinsic growth rates
$\mu_i$, strengths of intraspecific competition $\kappa_i$ and the covariance matrix $\sigma$
of the patch noise. Any real values are allowed.

Source: introduced here, for the landscape of S. N. Evans, A. Hening and S. J. Schreiber
(J. Math. Biol. 71(2) (2015) 325–359; numbering of arXiv:1404.6759v2, the version read:
Section 2), which is stated there for $n$ patches with $\kappa_i > 0$ and a covariance matrix
$\Sigma$. -/
structure NoisyPatchModel (ι : Type*) where
  /-- The intrinsic growth rate of each patch. -/
  μ : ι → ℝ
  /-- The strength of intraspecific competition in each patch. -/
  κ : ι → ℝ
  /-- The covariance matrix of the patch noise. -/
  σ : Matrix ι ι ℝ

namespace NoisyPatchModel

variable {ι : Type*} [Fintype ι] (L : NoisyPatchModel ι)

-- The stochastic growth rate `α · (μ - σ α / 2)` of a patch-selection strategy `α`.
noncomputable def stochasticGrowthRate (α : ι → ℝ) : ℝ :=
  α ⬝ᵥ (L.μ - (1 / 2 : ℝ) • (L.σ *ᵥ α))

-- The competition-weighted inner product `⟨α, β⟩_κ = ∑ i, κ i α i β i`.
def competitionInner (α β : ι → ℝ) : ℝ :=
  ∑ i, L.κ i * α i * β i

/-- **Invasion rate of a patch-selection strategy.** The invasion rate of $\beta$ into the resident
$\alpha$, when $\alpha \cdot (\mu - \sigma \alpha / 2) > 0$, is

$$
I(\alpha, \beta) = \beta \cdot (\mu - \sigma \beta / 2)
  - \frac{\langle \alpha, \beta \rangle_\kappa}{\langle \alpha, \alpha \rangle_\kappa}
  \, \alpha \cdot (\mu - \sigma \alpha / 2),
$$

with $\langle \alpha, \beta \rangle_\kappa = \sum_i \kappa_i \alpha_i \beta_i$ and $x / 0$
read as $0$; otherwise $I(\alpha, \beta) = \beta \cdot (\mu - \sigma \beta / 2)$.

Source: introduced here, for the invasion rate of S. N. Evans, A. Hening and S. J. Schreiber
(J. Math. Biol. 71(2) (2015) 325–359; numbering of arXiv:1404.6759v2, the version read:
Proposition 3.1, (3.4) and (3.5)), which is stated there for patch-selection strategies $\alpha$
and $\beta$. -/
noncomputable def invasionRate (α β : ι → ℝ) : ℝ :=
  if 0 < L.stochasticGrowthRate α then
    L.stochasticGrowthRate β -
      L.competitionInner α β / L.competitionInner α α * L.stochasticGrowthRate α
  else L.stochasticGrowthRate β

/-- **Evolutionarily stable patch-selection strategy.** A strategy $\alpha$, a probability vector,
is an ESS if it persists, $\alpha \cdot (\mu - \sigma \alpha / 2) > 0$, and $I(\alpha, \beta) < 0$
for every strategy $\beta \ne \alpha$.

Source: introduced here, for the evolutionarily stable strategies of S. N. Evans, A. Hening and
S. J. Schreiber (J. Math. Biol. 71(2) (2015) 325–359; numbering of arXiv:1404.6759v2, the version
read: Section 5), which are defined there as the strategies $\alpha$ with $I(\alpha, \beta) < 0$
for every strategy $\beta \ne \alpha$. -/
def IsESS (α : ι → ℝ) : Prop :=
  IsMixed α ∧ 0 < L.stochasticGrowthRate α ∧ ∀ β, IsMixed β → β ≠ α → L.invasionRate α β < 0

/-! ### The invasion rate into a persistent resident as a quadratic function -/

-- The invasion rate of `β` into a persistent resident `α`.
private noncomputable def rate (α β : ι → ℝ) : ℝ :=
  L.stochasticGrowthRate β -
    L.competitionInner α β / L.competitionInner α α * L.stochasticGrowthRate α

-- The partial derivatives of `β ↦ rate α β` at `β = α`.
private noncomputable def grad (α : ι → ℝ) (i : ι) : ℝ :=
  L.μ i - (L.σ *ᵥ α) i - L.κ i * α i * L.stochasticGrowthRate α / L.competitionInner α α

variable {L}

private theorem stochasticGrowthRate_eq (α : ι → ℝ) :
    L.stochasticGrowthRate α = α ⬝ᵥ L.μ - α ⬝ᵥ (L.σ *ᵥ α) / 2 := by
  rw [stochasticGrowthRate, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

private theorem competitionInner_add_right (α β d : ι → ℝ) :
    L.competitionInner α (β + d) = L.competitionInner α β + L.competitionInner α d := by
  simp only [competitionInner, Pi.add_apply, mul_add, sum_add_distrib]

private theorem competitionInner_nonneg (hκ : ∀ i, 0 < L.κ i) {α β : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) : 0 ≤ L.competitionInner α β :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hκ i).le (hα i)) (hβ i)

private theorem competitionInner_self_pos (hκ : ∀ i, 0 < L.κ i) {α : ι → ℝ} (hα : IsMixed α) :
    0 < L.competitionInner α α := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, α i ≠ 0 := by
    by_contra h
    simp only [mem_univ, true_and, not_exists, not_not] at h
    simp [h] at hα1
  refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
  · have := hα0 j
    have := hκ j
    positivity
  · have := (hα0 i).lt_of_ne' hi
    have := hκ i
    positivity

private theorem dotProduct_mulVec_comm (hσ : L.σ.IsHermitian) (u w : ι → ℝ) :
    u ⬝ᵥ (L.σ *ᵥ w) = w ⬝ᵥ (L.σ *ᵥ u) := by
  have h : L.σᵀ = L.σ := by simpa using hσ.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

-- `rate α α = 0` for a resident with `⟨α, α⟩_κ ≠ 0`.
private theorem rate_self {α : ι → ℝ} (hK : L.competitionInner α α ≠ 0) : L.rate α α = 0 := by
  rw [rate, div_self hK, one_mul, sub_self]

-- `∑ i, α i g α i = -(α · σ α) / 2`.
private theorem sum_mul_grad {α : ι → ℝ} (hK : L.competitionInner α α ≠ 0) :
    ∑ i, α i * L.grad α i = -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 := by
  have hsum : ∑ i, α i * L.grad α i = α ⬝ᵥ L.μ - α ⬝ᵥ (L.σ *ᵥ α) -
      L.stochasticGrowthRate α / L.competitionInner α α * L.competitionInner α α := by
    simp only [grad, competitionInner, dotProduct, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, div_mul_cancel₀ _ hK, stochasticGrowthRate_eq]
  ring

-- The exact quadratic expansion `rate α (α + d) = ∑ i, g α i d i - (d · σ d) / 2`.
private theorem rate_add (hσ : L.σ.IsHermitian) {α : ι → ℝ} (hK : L.competitionInner α α ≠ 0)
    (d : ι → ℝ) :
    L.rate α (α + d) = ∑ i, L.grad α i * d i - d ⬝ᵥ (L.σ *ᵥ d) / 2 := by
  have hgrad : ∑ i, L.grad α i * d i = d ⬝ᵥ L.μ - d ⬝ᵥ (L.σ *ᵥ α) -
      L.stochasticGrowthRate α / L.competitionInner α α * L.competitionInner α d := by
    simp only [grad, competitionInner, dotProduct, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    · congr 1
      · exact sum_congr rfl fun i _ => by ring
      · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have hquad : (α + d) ⬝ᵥ (L.σ *ᵥ (α + d)) =
      α ⬝ᵥ (L.σ *ᵥ α) + 2 * (d ⬝ᵥ (L.σ *ᵥ α)) + d ⬝ᵥ (L.σ *ᵥ d) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_comm hσ α d]
    ring
  rw [hgrad, rate, stochasticGrowthRate_eq (α + d), stochasticGrowthRate_eq α, hquad,
    competitionInner_add_right, add_dotProduct]
  field_simp
  ring

-- Moving from `α` by `t d`: `rate α (α + t d) = t ∑ i, g α i d i - t² (d · σ d) / 2`.
private theorem rate_add_smul (hσ : L.σ.IsHermitian) {α : ι → ℝ}
    (hK : L.competitionInner α α ≠ 0) (d : ι → ℝ) (t : ℝ) :
    L.rate α (α + t • d) = t * ∑ i, L.grad α i * d i - t ^ 2 * (d ⬝ᵥ (L.σ *ᵥ d)) / 2 := by
  rw [rate_add hσ hK, mulVec_smul, dotProduct_smul, smul_dotProduct, mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i, L.grad α i * (t * d i) = ∑ i, t * (L.grad α i * d i) from
    sum_congr rfl fun i _ => by ring]
  ring

/-! ### First-order conditions -/

-- The first-order conditions are necessary: if `rate α β ≤ 0` on the simplex, then
-- `g α j ≤ -(α · σ α) / 2` at every patch `j`.
private theorem grad_le_of_rate_nonpos (hσ : L.σ.IsHermitian) {α : ι → ℝ} (hα : IsMixed α)
    (hK : L.competitionInner α α ≠ 0) (h : ∀ β, IsMixed β → L.rate α β ≤ 0) (j : ι) :
    L.grad α j ≤ -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 := by
  classical
  set d : ι → ℝ := Pi.single j 1 - α
  set G := ∑ i, L.grad α i * d i
  set Q := d ⬝ᵥ (L.σ *ᵥ d)
  have hG : G = L.grad α j - -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 := by
    simp only [G, d, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [← sum_mul_grad hK]
    congr 1
    · simp [Pi.single_apply]
    · exact sum_congr rfl fun i _ => by ring
  by_contra hlt
  have hGpos : 0 < G := by rw [hG]; linarith [not_le.1 hlt]
  set t := min 1 (G / (|Q| + 1))
  have hQ1 : 0 < |Q| + 1 := by positivity
  have ht0 : 0 < t := lt_min one_pos (div_pos hGpos hQ1)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htG : t ≤ G / (|Q| + 1) := min_le_right _ _
  have hle := h _ (add_smul_sub_mem_simplex hα (isMixed_single j) ht0.le ht1)
  rw [rate_add_smul hσ hK] at hle
  -- `t G ≤ t² Q / 2 ≤ t² |Q| / 2 < t G`
  have h1 : t * (t * Q) ≤ t * (t * |Q|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self Q) ht0.le) ht0.le
  have h2 : t * |Q| < G := by
    calc t * |Q| ≤ G / (|Q| + 1) * |Q| := mul_le_mul_of_nonneg_right htG (abs_nonneg Q)
      _ < G := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hQ1]
        nlinarith [abs_nonneg Q]
  nlinarith

-- The first-order conditions are sufficient when `σ` is positive definite.
private theorem rate_neg_of_grad_le (hσ : L.σ.PosDef) {α : ι → ℝ}
    (hK : L.competitionInner α α ≠ 0) (h : ∀ j, L.grad α j ≤ -(α ⬝ᵥ (L.σ *ᵥ α)) / 2)
    {β : ι → ℝ} (hβ : IsMixed β) (hβα : β ≠ α) : L.rate α β < 0 := by
  have hd : β - α ≠ 0 := sub_ne_zero.2 hβα
  have hβeq : β = α + (β - α) := by abel
  have hpos : 0 < (β - α) ⬝ᵥ (L.σ *ᵥ (β - α)) := by
    simpa using hσ.dotProduct_mulVec_pos hd
  have hlin : ∑ i, L.grad α i * (β - α) i ≤ 0 := by
    have hsplit : ∑ i, L.grad α i * (β - α) i =
        β ⬝ᵥ (fun i => L.grad α i) - ∑ i, α i * L.grad α i := by
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, dotProduct]
      congr 1 <;> exact sum_congr rfl fun i _ => by ring
    rw [hsplit, sum_mul_grad hK]
    linarith [hβ.dotProduct_le h]
  rw [hβeq, rate_add hσ.isHermitian hK]
  linarith

-- A resident satisfying the first-order conditions persists when some strategy persists.
private theorem stochasticGrowthRate_pos (hκ : ∀ i, 0 < L.κ i) {α : ι → ℝ} (hα : IsMixed α)
    (h : ∀ β, IsMixed β → L.rate α β ≤ 0)
    (hmax : ∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β) :
    0 < L.stochasticGrowthRate α := by
  obtain ⟨β, hβ, hβpos⟩ := hmax
  by_contra hle
  have hle := not_lt.1 hle
  have hK := competitionInner_self_pos hκ hα
  have hKβ := competitionInner_nonneg hκ hα.1 hβ.1
  have hr := h β hβ
  rw [rate] at hr
  have : 0 ≤ L.competitionInner α β / L.competitionInner α α := div_nonneg hKβ hK.le
  nlinarith

-- The characterization of ESSs by the first-order conditions.
private theorem isESS_iff_grad_le (hκ : ∀ i, 0 < L.κ i) (hσ : L.σ.PosDef)
    (hmax : ∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β) (α : ι → ℝ) :
    L.IsESS α ↔ IsMixed α ∧ ∀ j, L.grad α j ≤ -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 := by
  constructor
  · rintro ⟨hα, hpos, hinv⟩
    have hK := (competitionInner_self_pos hκ hα).ne'
    refine ⟨hα, grad_le_of_rate_nonpos hσ.isHermitian hα hK fun β hβ => ?_⟩
    by_cases hβα : β = α
    · rw [hβα, rate_self hK]
    · have := hinv β hβ hβα
      simp only [invasionRate, hpos, ↓reduceIte] at this
      exact this.le
  · rintro ⟨hα, hgrad⟩
    have hK := (competitionInner_self_pos hκ hα).ne'
    have hrate : ∀ β, IsMixed β → L.rate α β ≤ 0 := fun β hβ => by
      by_cases hβα : β = α
      · rw [hβα, rate_self hK]
      · exact (rate_neg_of_grad_le hσ hK hgrad hβ hβα).le
    have hpos := stochasticGrowthRate_pos hκ hα hrate hmax
    refine ⟨hα, hpos, fun β hβ hβα => ?_⟩
    simp only [invasionRate, hpos, ↓reduceIte]
    exact rate_neg_of_grad_le hσ hK hgrad hβ hβα

-- On the patches an ESS uses, the first-order conditions are equalities.
private theorem grad_eq_of_isESS (hκ : ∀ i, 0 < L.κ i) (hσ : L.σ.IsHermitian) {α : ι → ℝ}
    (h : L.IsESS α) {i : ι} (hi : 0 < α i) : L.grad α i = -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 := by
  obtain ⟨hα, hpos, hinv⟩ := h
  have hK := (competitionInner_self_pos hκ hα).ne'
  have hle := grad_le_of_rate_nonpos hσ hα hK fun β hβ => by
    by_cases hβα : β = α
    · rw [hβα, rate_self hK]
    · have := hinv β hβ hβα
      simp only [invasionRate, hpos, ↓reduceIte] at this
      exact this.le
  set c := -(α ⬝ᵥ (L.σ *ᵥ α)) / 2
  -- `∑ j, α j (c - g α j) = 0` with nonnegative terms
  have hsum : ∑ j, α j * (c - L.grad α j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hα.2, one_mul, sum_mul_grad hK, c, sub_self]
  have hterm := (sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hα.1 j) (sub_nonneg.2 (hle j))).1 hsum i (mem_univ i)
  rcases mul_eq_zero.1 hterm with h0 | h0
  · exact absurd h0 hi.ne'
  · linarith

-- The source's equation (5.1) at patch `i` is `g α i = -(α · σ α) / 2`.
private theorem eq51_iff {α : ι → ℝ} (i : ι) :
    -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 = L.μ i -
        L.κ i * α i * (α ⬝ᵥ (2 • L.μ - L.σ *ᵥ α)) / (2 * L.competitionInner α α) -
        ∑ j, L.σ i j * α j ↔
      L.grad α i = -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 := by
  have h1 : L.κ i * α i * (α ⬝ᵥ (2 • L.μ - L.σ *ᵥ α)) / (2 * L.competitionInner α α) =
      L.κ i * α i * L.stochasticGrowthRate α / L.competitionInner α α := by
    rw [stochasticGrowthRate_eq, dotProduct_sub, dotProduct_smul, nsmul_eq_mul]
    field_simp
    ring
  have h2 : ∑ j, L.σ i j * α j = (L.σ *ᵥ α) i := rfl
  rw [grad, h1, h2]
  constructor <;> intro h <;> linarith

-- The partial derivatives at a pure strategy.
private theorem grad_single_of_ne [DecidableEq ι] {i j : ι} (hji : j ≠ i) :
    L.grad (Pi.single i 1) j = L.μ j - L.σ j i := by
  simp [grad, hji]

private theorem dotProduct_single_mulVec_single [DecidableEq ι] (i : ι) :
    Pi.single i 1 ⬝ᵥ (L.σ *ᵥ Pi.single i 1) = L.σ i i := by
  rw [mulVec_single_one, single_one_dotProduct]
  rfl

private theorem grad_single_self [DecidableEq ι] (hκ : ∀ i, 0 < L.κ i) (i : ι) :
    L.grad (Pi.single i 1) i = -(L.σ i i) / 2 := by
  have hK := (competitionInner_self_pos hκ (isMixed_single i)).ne'
  have h := sum_mul_grad (L := L) hK
  rw [dotProduct_single_mulVec_single] at h
  rw [← h, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-! ### The theorem -/

/-- **Evolutionarily stable patch-selection strategies under environmental noise.** Let `κ i > 0`
for every patch, let the covariance matrix `σ` be positive definite, and let some strategy
persist, `α · (μ - σ α / 2) > 0`. Then:

1. an ESS `α` satisfies, at every patch `i` with `α i > 0`,
   `-(α · σ α) / 2 = μ i - κ i α i (α · (2 μ - σ α)) / (2 ⟨α, α⟩_κ) - ∑ j, σ i j α j`;
   conversely, a strategy that satisfies these equations at every patch is an ESS;
2. using only patch `i` is an ESS if and only if, for every `j ≠ i`,
   `μ j - σ j j / 2 ≤ -σ j j / 2 + σ i j - σ i i / 2`;
3. in a landscape of two patches, there is a mixed ESS, using both patches, whenever
   `μ j - σ j j / 2 > -σ j j / 2 + σ i j - σ i i / 2` for both patches `i` and the other patch `j`.

Source's version: Theorem 5.1 states the equations of item 1 for an ESS whose support has at least
two patches, and their converse only for a strategy that uses every patch; it states the condition
of item 2 with a strict inequality.

Source: S. N. Evans, A. Hening and S. J. Schreiber, J. Math. Biol. 71(2) (2015) 325–359,
numbering of arXiv:1404.6759v2 (the version read): Theorem 5.1; the one-patch case of item 1, the
converse for a strategy that misses a patch, and the non-strict condition of item 2 are derived
here. -/
theorem isESS_characterization [DecidableEq ι] (hκ : ∀ i, 0 < L.κ i) (hσ : L.σ.PosDef)
    (hmax : ∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β) :
    (∀ α, L.IsESS α → ∀ i, 0 < α i →
      -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 = L.μ i -
        L.κ i * α i * (α ⬝ᵥ (2 • L.μ - L.σ *ᵥ α)) / (2 * L.competitionInner α α) -
        ∑ j, L.σ i j * α j) ∧
    (∀ α, IsMixed α → (∀ i, -(α ⬝ᵥ (L.σ *ᵥ α)) / 2 = L.μ i -
        L.κ i * α i * (α ⬝ᵥ (2 • L.μ - L.σ *ᵥ α)) / (2 * L.competitionInner α α) -
        ∑ j, L.σ i j * α j) → L.IsESS α) ∧
    (∀ i, L.IsESS (Pi.single i 1) ↔
      ∀ j, j ≠ i → L.μ j - L.σ j j / 2 ≤ -(L.σ j j / 2) + L.σ i j - L.σ i i / 2) ∧
    (Fintype.card ι = 2 →
      (∀ i j, j ≠ i → L.μ j - L.σ j j / 2 > -(L.σ j j / 2) + L.σ i j - L.σ i i / 2) →
      ∃ α, L.IsESS α ∧ ∀ i, 0 < α i) := by
  have hsym : ∀ i j, L.σ j i = L.σ i j := fun i j => by
    simpa using hσ.isHermitian.apply i j
  refine ⟨fun α h i hi => (eq51_iff i).2 (grad_eq_of_isESS hκ hσ.isHermitian h hi),
    fun α hα h => (isESS_iff_grad_le hκ hσ hmax α).2 ⟨hα, fun j => ((eq51_iff j).1 (h j)).le⟩,
    fun i => ?_, fun hcard h53 => ?_⟩
  · -- pure strategies
    rw [isESS_iff_grad_le hκ hσ hmax]
    simp only [isMixed_single, true_and, dotProduct_single_mulVec_single]
    refine ⟨fun h j hji => ?_, fun h j => ?_⟩
    · have := h j
      rw [grad_single_of_ne hji, hsym] at this
      linarith
    · by_cases hji : j = i
      · rw [hji, grad_single_self hκ]
      · have := h j hji
        rw [grad_single_of_ne hji, hsym]
        linarith
  · -- two patches: a zero of `g α_t b - g α_t a` along the edge from `e_a` to `e_b`
    obtain ⟨a, b, hab, huniv⟩ := card_eq_two.1 (show #(univ : Finset ι) = 2 from hcard)
    have hba : b ≠ a := hab.symm
    have hmem : ∀ k, k = a ∨ k = b := fun k => by
      have := mem_univ k
      rw [huniv] at this
      simpa using this
    let path : ℝ → ι → ℝ := fun t => Pi.single a 1 + t • (Pi.single b 1 - Pi.single a 1)
    have hpa : ∀ t, path t a = 1 - t := fun t => by
      simp [path, hab]
      ring
    have hpb : ∀ t, path t b = t := fun t => by
      simp [path, hba]
    have hmixed : ∀ t, 0 ≤ t → t ≤ 1 → IsMixed (path t) := fun t ht0 ht1 =>
      add_smul_sub_mem_simplex (isMixed_single a) (isMixed_single b) ht0 ht1
    have hK : ∀ t, 0 ≤ t → t ≤ 1 → L.competitionInner (path t) (path t) ≠ 0 :=
      fun t ht0 ht1 => (competitionInner_self_pos hκ (hmixed t ht0 ht1)).ne'
    let F : ℝ → ℝ := fun t => L.grad (path t) b - L.grad (path t) a
    have hcont : ContinuousOn F (Set.Icc 0 1) := by
      have hpath : Continuous path := by
        simp only [path]
        fun_prop
      have hmulVec : ∀ k, Continuous fun t => (L.σ *ᵥ path t) k := fun k => by
        simp only [mulVec, dotProduct]
        fun_prop
      have hv : Continuous fun t => L.stochasticGrowthRate (path t) := by
        simp only [stochasticGrowthRate_eq, dotProduct]
        have := hmulVec
        fun_prop
      have hKc : Continuous fun t => L.competitionInner (path t) (path t) := by
        simp only [competitionInner]
        fun_prop
      have hg : ∀ k, ContinuousOn (fun t => L.grad (path t) k) (Set.Icc 0 1) := fun k => by
        simp only [grad]
        refine ((continuous_const.sub (hmulVec k)).continuousOn).sub
          (ContinuousOn.div (by fun_prop) hKc.continuousOn fun t ht => hK t ht.1 ht.2)
      exact (hg b).sub (hg a)
    have hF0 : 0 < F 0 := by
      have h := h53 a b hba
      simp only [F, path, zero_smul, add_zero]
      rw [grad_single_of_ne hba, grad_single_self hκ, hsym]
      linarith
    have hF1 : F 1 < 0 := by
      have h := h53 b a hab
      have hp1 : path 1 = Pi.single b 1 := by simp [path]
      simp only [F, hp1]
      rw [grad_single_of_ne hab, grad_single_self hκ, hsym b a] at *
      linarith
    obtain ⟨t, ⟨ht0, ht1⟩, hzero⟩ :=
      intermediate_value_Ioo' zero_le_one hcont ⟨hF1, hF0⟩
    have hKt := hK t ht0.le ht1.le
    -- `g` takes the same value at both patches, so it is `-(α · σ α) / 2` there
    have hsum := sum_mul_grad (L := L) hKt
    rw [huniv, sum_pair hab, hpa, hpb] at hsum
    have hgab : L.grad (path t) b = L.grad (path t) a := by
      simp only [F] at hzero
      linarith
    have hga : L.grad (path t) a = -(path t ⬝ᵥ (L.σ *ᵥ path t)) / 2 := by
      rw [hgab] at hsum
      linarith
    refine ⟨path t, (isESS_iff_grad_le hκ hσ hmax _).2 ⟨hmixed t ht0.le ht1.le, fun j => ?_⟩,
      fun k => ?_⟩
    · rcases hmem j with rfl | rfl
      · exact hga.le
      · rw [hgab]
        exact hga.le
    · rcases hmem k with rfl | rfl
      · rw [hpa]
        linarith
      · rw [hpb]
        exact ht0

-- The source's definition of an ESS, `I(α, β) < 0` for every strategy `β ≠ α` with the invasion
-- rate into a resident that does not persist taken as `β · (μ - σ β / 2)`, agrees with `IsESS`
-- when some strategy persists.
theorem isESS_iff_forall_invasionRate_neg
    (hmax : ∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β) (α : ι → ℝ) :
    L.IsESS α ↔ IsMixed α ∧ ∀ β, IsMixed β → β ≠ α → L.invasionRate α β < 0 := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hα, h⟩ => ⟨hα, ?_, h⟩⟩
  by_contra hle
  obtain ⟨β, hβ, hβpos⟩ := hmax
  have hβα : β ≠ α := by
    rintro rfl
    exact hle hβpos
  have := h β hβ hβα
  simp only [invasionRate, hle, ↓reduceIte] at this
  linarith

-- With `I(s, t)` as the payoff of `t` against `s`, `IsESS` is Maynard Smith's evolutionary
-- stability when `κ > 0`, `σ` is positive definite and some strategy persists.
theorem isESS_iff_isEvolutionarilyStable (hκ : ∀ i, 0 < L.κ i) (hσ : L.σ.PosDef)
    (hmax : ∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β) (α : {β : ι → ℝ // IsMixed β}) :
    L.IsESS α.1 ↔ MathlibExt.GameTheory.EvolutionaryGame.IsEvolutionarilyStable
      (fun t s : {β : ι → ℝ // IsMixed β} => L.invasionRate s.1 t.1) α := by
  have hK := (competitionInner_self_pos hκ α.2).ne'
  have hself : 0 < L.stochasticGrowthRate α.1 → L.invasionRate α.1 α.1 = 0 := fun hpos => by
    simp only [invasionRate, hpos, ↓reduceIte, div_self hK, one_mul, sub_self]
  constructor
  · rintro ⟨-, hpos, hinv⟩ t ht
    left
    dsimp only
    rw [hself hpos]
    exact hinv t.1 t.2 fun h => ht (Subtype.ext h)
  · intro h
    by_cases hpos : 0 < L.stochasticGrowthRate α.1
    · have hrate : ∀ β, IsMixed β → L.rate α.1 β ≤ 0 := fun β hβ => by
        by_cases hβα : β = α.1
        · rw [hβα, rate_self hK]
        · have hb := h ⟨β, hβ⟩ fun h' => hβα (congrArg Subtype.val h')
          have hle : L.invasionRate α.1 β ≤ 0 := by
            rcases hb with hb | hb
            · dsimp only at hb
              rw [hself hpos] at hb
              exact hb.le
            · dsimp only at hb
              rw [hself hpos] at hb
              exact hb.1.le
          simpa only [invasionRate, hpos, ↓reduceIte, rate] using hle
      exact (isESS_iff_grad_le hκ hσ hmax α.1).2
        ⟨α.2, grad_le_of_rate_nonpos hσ.isHermitian α.2 hK hrate⟩
    · exfalso
      obtain ⟨β, hβ, hβpos⟩ := hmax
      have hβα : (⟨β, hβ⟩ : {β : ι → ℝ // IsMixed β}) ≠ α := fun h' => by
        rw [← h'] at hpos
        exact hpos hβpos
      rcases h ⟨β, hβ⟩ hβα with hb | hb
      · simp only [invasionRate, hpos, ↓reduceIte] at hb
        linarith [not_lt.1 hpos]
      · simp only [invasionRate, hpos, ↓reduceIte] at hb
        linarith [not_lt.1 hpos, hb.1]

end NoisyPatchModel

/-- **Noise can make an ESS use a sink patch.** There is a landscape of two patches, with `κ > 0`,
positive definite `σ` and a persistent strategy, with an ESS that uses a patch `i` with `μ i < 0`.

Source: S. N. Evans, A. Hening and S. J. Schreiber, J. Math. Biol. 71(2) (2015) 325–359,
numbering of arXiv:1404.6759v2 (the version read): Section 5, the discussion of (5.4); the
landscape of the example is chosen here. -/
theorem exists_isESS_pos_weight_on_sink_patch :
    ∃ L : NoisyPatchModel (Fin 2), (∀ i, 0 < L.κ i) ∧ L.σ.PosDef ∧
      (∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β) ∧
      ∃ α, L.IsESS α ∧ ∃ i, L.μ i < 0 ∧ 0 < α i := by
  let L : NoisyPatchModel (Fin 2) := ⟨![1, -1 / 4], ![1, 1], diagonal ![1, 1 / 2]⟩
  have hκ : ∀ i, 0 < L.κ i := fun i => by fin_cases i <;> simp [L]
  have hσ : L.σ.PosDef := PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hmax : ∃ β, IsMixed β ∧ 0 < L.stochasticGrowthRate β := by
    refine ⟨Pi.single 0 1, isMixed_single 0, ?_⟩
    simp [L, NoisyPatchModel.stochasticGrowthRate, dotProduct, Fin.sum_univ_two]
    norm_num
  obtain ⟨α, hα, hpos⟩ := ((L.isESS_characterization hκ hσ hmax).2.2.2) (by simp) fun i j hji => by
    fin_cases i <;> fin_cases j <;> simp_all [L] <;> norm_num
  exact ⟨L, hκ, hσ, hmax, α, hα, 1, by simp [L]; norm_num, hpos 1⟩

end Domains.Biology.Ecology.NoisyPatchSelection
