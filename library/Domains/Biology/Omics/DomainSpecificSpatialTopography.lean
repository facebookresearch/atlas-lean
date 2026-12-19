/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathlibExt.Analysis.SpecialFunctions.Log.ENNRealLogProd

/-!
# Domain-specific spatial topography

All genes share the domain assignment and the isodepth of each domain. Slopes and intercepts
vary by gene and domain. The differential below is for one smooth piece, not across boundaries.
The count law is fixed when comparing models, but can depend on the observation. In particular,
the UMI model at row `i` can use the Poisson law with mean `Uᵢ exp(z)` at log expression `z`.

## References

* [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using spatial
mixture-of-experts* (§2.3, equations (4)–(8), and §2.5)][chitra2025gastonmix].
-/

@[expose] public section

namespace Domains.Biology.Omics.DomainSpecificSpatialTopography

/-- **Domain-specific spatial topography model.** For a tissue subset of `ℝ²`, `P` domains and
`G` genes, each tissue point belongs to exactly one region. Each domain has a `C¹` real depth
on the plane and a real slope and intercept per gene. No shape, nonemptiness, or off-tissue
partition condition is imposed on the regions.

Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
spatial mixture-of-experts* (§2.3, (4)–(8))][chitra2025gastonmix]. -/
structure Model (tissue : Set (ℝ × ℝ)) (P G : ℕ) where
  /--
  **Region of domain `p`.** A subset of `ℝ²` for each of the `P` labels; membership is the
  domain indicator.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.3)][chitra2025gastonmix]. -/
  region : Fin P → Set (ℝ × ℝ)
  /--
  **One-hot assignment.** Each tissue point belongs to exactly one region.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.3, (8))][chitra2025gastonmix]. -/
  oneHot : ∀ x ∈ tissue, ∃! p, x ∈ region p
  /--
  **Domain isodepth.** Each domain has one real-valued coordinate function on the plane.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.3)][chitra2025gastonmix]. -/
  depth : Fin P → ℝ × ℝ → ℝ
  /--
  **Smoothness of isodepth.** For each domain `p`, `depth p` is `C¹` on all of `ℝ²`.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.3, (8))][chitra2025gastonmix]. -/
  depth_contDiff : ∀ p, ContDiff ℝ 1 (depth p)
  /--
  **Response slope.** A real coefficient `βₚᵍ` for each domain and gene.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.3, (6))][chitra2025gastonmix]. -/
  slope : Fin P → Fin G → ℝ
  /--
  **Response intercept.** A real offset `αₚᵍ` for each domain and gene.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.3, (6))][chitra2025gastonmix]. -/
  intercept : Fin P → Fin G → ℝ

variable {tissue : Set (ℝ × ℝ)} {P G N : ℕ}

/-- **Indicator normalization.** For any model and any tissue point `x`, the real-valued
region indicators satisfy `∑ p, 1_{region p}(x) = 1`.

Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
spatial mixture-of-experts* (§2.3, (8))][chitra2025gastonmix]. -/
theorem Model.sum_indicator_one (m : Model tissue P G) (x : tissue) :
    ∑ p, (m.region p).indicator (fun _ => (1 : ℝ)) x = 1 := by
  classical
  obtain ⟨p, hp, h⟩ := m.oneHot x x.property
  rw [Finset.sum_eq_single p, Set.indicator_of_mem hp]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hj' => hj (h j hj')) _
  · simp

/-- **Affine expression piece.** At any point `x` of the plane, the response for domain `p`
and gene `g` is `slope p g * depth p x + intercept p g`, before applying the indicator.

Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
spatial mixture-of-experts* (§2.3, (6))][chitra2025gastonmix]. -/
def Model.piece (m : Model tissue P G) (p : Fin P) (g : Fin G) (x : ℝ × ℝ) : ℝ :=
  m.slope p g * m.depth p x + m.intercept p g

/-- **Smoothness of a piece.** For every domain `p` and gene `g` of a model, the affine
function of the `C¹` depth, `piece p g`, is `C¹` on the plane.

Source: derived here from [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients
and domains using spatial mixture-of-experts* (§2.3, (6))][chitra2025gastonmix]. -/
theorem Model.contDiff_piece (m : Model tissue P G) (p : Fin P) (g : Fin G) :
    ContDiff ℝ 1 (m.piece p g) :=
  (contDiff_const.mul (m.depth_contDiff p)).add contDiff_const

/-- **Differential of a piece.** At every point `x` of the plane, the Fréchet derivative of
`piece p g` is `slope p g` times the derivative of `depth p` at `x`. This concerns the smooth
piece, not the indicator or the tissue expression across a region boundary.

Source: derived here in covector form from [U. Chitra et al., *GASTON-Mix: a unified model of
spatial gradients and domains using spatial mixture-of-experts* (§2.3,
(5)–(6))][chitra2025gastonmix]. -/
theorem Model.fderiv_piece (m : Model tissue P G) (p : Fin P) (g : Fin G) (x : ℝ × ℝ) :
    fderiv ℝ (m.piece p g) x = m.slope p g • fderiv ℝ (m.depth p) x := by
  exact ((((m.depth_contDiff p).differentiable_one x).hasFDerivAt.const_mul
    (m.slope p g)).add_const (m.intercept p g)).fderiv

/-- **Tissue expression.** For gene `g` and tissue point `x`, sum `piece p g x` over the
regions containing `x`, with zero contribution from every other region.

Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
spatial mixture-of-experts* (§2.3, (4) and (7))][chitra2025gastonmix]. -/
noncomputable def Model.expression (m : Model tissue P G) (g : Fin G) (x : tissue) : ℝ :=
  ∑ p, (m.region p).indicator (m.piece p g) x

/-- **Expression on its region.** For any model, gene `g` and tissue point `x` in region `p`,
`expression g x = piece p g x`.

Source: derived here from the one-hot constraint and expression in [U. Chitra et al.,
*GASTON-Mix: a unified model of spatial gradients and domains using spatial mixture-of-experts*
(§2.3, (7))][chitra2025gastonmix]. -/
theorem Model.expression_of_mem (m : Model tissue P G) (g : Fin G) (x : tissue) (p : Fin P)
    (hp : (x : ℝ × ℝ) ∈ m.region p) : m.expression g x = m.piece p g x := by
  classical
  obtain ⟨q, _, hq⟩ := m.oneHot x x.property
  unfold Model.expression
  rw [Finset.sum_eq_single p, Set.indicator_of_mem hp]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h => hj ((hq j h).trans (hq p hp).symm)) _
  · simp

/-- **Finite count observations.** Each of `N` rows specifies a tissue location and one
natural-number count for each of `G` genes. Distinct rows may share the same location.

Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
spatial mixture-of-experts* (§§2.3 and 2.5)][chitra2025gastonmix]. -/
structure Observations (tissue : Set (ℝ × ℝ)) (N G : ℕ) where
  /--
  **Observation location.** Row `i` specifies a point of the tissue.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.3)][chitra2025gastonmix]. -/
  spot : Fin N → tissue
  /--
  **Observed gene count.** A natural-number count for each observation index and gene.

  Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
  spatial mixture-of-experts* (§2.5)][chitra2025gastonmix]. -/
  count : Fin N → Fin G → ℕ

/-- **Count likelihood.** Given a fixed family `law i z` of count distributions indexed by
observation `i` and expression `z`, take the product over genes `g` and rows `i` of the real
mass assigned to `count i g` at `z = m.expression g (a.spot i)`. An empty product is one.
The family can use row-specific UMI totals; it is not part of the fitted model.

Source: product form of [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and
domains using spatial mixture-of-experts* (§2.3, (8), and §2.5)][chitra2025gastonmix], with the
row-dependent probability model. -/
noncomputable def Observations.likelihood (a : Observations tissue N G) (law : Fin N → ℝ → PMF ℕ)
    (m : Model tissue P G) : ℝ :=
  ∏ g, ∏ i, ((law i (m.expression g (a.spot i))) (a.count i g)).toReal

/-- **Range of the likelihood.** For any finite counts, observation-indexed count laws and
admissible model, the real product likelihood lies in the closed interval `[0, 1]`.

Source: derived here from the bounds on each probability mass. -/
theorem Observations.likelihood_mem_unitInterval (a : Observations tissue N G)
    (law : Fin N → ℝ → PMF ℕ) (m : Model tissue P G) : a.likelihood law m ∈ Set.Icc 0 1 := by
  unfold Observations.likelihood
  constructor
  · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  · apply Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    intro g _
    apply Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg)
    intro i _
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((law i (m.expression g (a.spot i))).coe_le_one (a.count i g))

/-- **Summed log likelihood.** For the fixed laws `law i z`, sum over genes `g` and rows `i`
the extended-real logarithm of the mass of `count i g` at `z = m.expression g (a.spot i)`.
An impossible count contributes `⊥`; an empty sum is zero.

Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
spatial mixture-of-experts* (§2.3, (8), and §2.5)][chitra2025gastonmix]. -/
noncomputable def Observations.logLikelihood (a : Observations tissue N G) (law : Fin N → ℝ → PMF ℕ)
    (m : Model tissue P G) : EReal :=
  ∑ g, ∑ i, ENNReal.log ((law i (m.expression g (a.spot i))) (a.count i g))

/-- **Log of the product likelihood.** For any finite observations, row-specific count laws
and model, the summed log likelihood equals `ENNReal.log (ENNReal.ofReal (a.likelihood law m))`,
including when the likelihood vanishes.

Source: derived here for the objective of [U. Chitra et al., *GASTON-Mix: a unified model of
spatial gradients and domains using spatial mixture-of-experts* (§2.3,
(8))][chitra2025gastonmix]. -/
theorem Observations.logLikelihood_eq_log (a : Observations tissue N G) (law : Fin N → ℝ → PMF ℕ)
    (m : Model tissue P G) :
    a.logLikelihood law m = ENNReal.log (ENNReal.ofReal (a.likelihood law m)) := by
  unfold Observations.likelihood Observations.logLikelihood
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg), ENNReal.log_prod]
  congr 1
  funext g
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), ENNReal.log_prod]
  simp only [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- **Maximum-likelihood model.** For fixed observations `a`, laws `law i z`, tissue and
numbers of domains and genes, `m` has likelihood at least as large as that of every admissible
model on the same tissue with those dimensions. This does not assert attainment.

Source: [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and domains using
spatial mixture-of-experts* (§2.3, (8), and §2.5)][chitra2025gastonmix]. -/
def IsMaximumLikelihood (a : Observations tissue N G) (law : Fin N → ℝ → PMF ℕ)
    (m : Model tissue P G) : Prop :=
  IsMaxOn (a.likelihood law) Set.univ m

/-- **Equivalent likelihood maximizers.** With observations and row-specific laws fixed, `m`
maximizes the product likelihood if and only if every admissible `other` has summed log
likelihood at most that of `m`. Models assigning zero mass to a count are included.

Source: derived here for [U. Chitra et al., *GASTON-Mix: a unified model of spatial gradients and
domains using spatial mixture-of-experts* (§2.3, (8))][chitra2025gastonmix]. -/
theorem isMaximumLikelihood_iff (a : Observations tissue N G) (law : Fin N → ℝ → PMF ℕ)
    (m : Model tissue P G) : IsMaximumLikelihood a law m ↔
      ∀ other : Model tissue P G, a.logLikelihood law other ≤ a.logLikelihood law m := by
  rw [IsMaximumLikelihood, isMaxOn_univ_iff]
  apply forall_congr'
  intro other
  rw [a.logLikelihood_eq_log, a.logLikelihood_eq_log, ENNReal.log_le_log_iff]
  exact (ENNReal.ofReal_le_ofReal_iff (a.likelihood_mem_unitInterval law m).1).symm

end Domains.Biology.Omics.DomainSpecificSpatialTopography
