/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.RobustScreening
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Optimal screening revenue under small perturbations of the types

In a screening environment with finitely many types, the optimal revenue of a screening problem
is a continuous function of the prior (`ScreeningEnvironment.continuous_optimalRevenue`). In every
screening environment, for each `ε > 0` there is `δ > 0`, depending only on `ε` and the
environment, such that every mechanism `(x, t)` has a replacement `(x', t')` in which every type
within distance `δ` of a type `θ` pays more than `t θ - ε`, and whose expected payment under every
prior `δ`-close to a prior `π` exceeds the expected payment of `t` under `π` minus `ε`
(`ScreeningEnvironment.exists_robust_isMechanism`).

## Main definitions

* `AreDeltaClose`: two priors are `δ`-close when a finite measurable partition into sets of
  pairwise distances below `δ` gives each set the same probability under both.

## Main results

* `ScreeningEnvironment.continuous_optimalRevenue`: with finitely many types, the optimal revenue
  is a continuous function of the prior.
* `ScreeningEnvironment.exists_robust_isMechanism`: mechanisms robust to small type perturbations.

## References

* The repository page [Optimal screening profit is continuous and robust to small type perturbations](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Economics/information-economics-and-contracts/screening/robust-multidimensional-screening/optimal-screening-profit-is-continuous-and-robust-to-small-type-perturbations.md),
  which credits G. Carroll, "Robustness and separation in multidimensional screening",
  *Econometrica* 85(2) (2017), 453–488, Section 4.1, Lemma 4.2, with the proof in the Appendix, and
  Lemma 4.3, due to Madarász and Prat (2012) (not read; unverified).
-/

public section

open MeasureTheory Set Filter Topology NNReal Function

namespace Domains.Economics.MechanismDesign.RobustScreening

section USC

variable {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace Y]

-- The maximisers in `K` of `g (·, y)`.
private def argmaxSet (K : Set Z) (g : Z × Y → ℝ) (y : Y) : Set Z :=
  {z | z ∈ K ∧ ∀ z' ∈ K, g (z', y) ≤ g (z, y)}

omit [CompactSpace Z] in
-- The maximisers form a closed set.
private theorem isClosed_argmaxSet {K : Set Z} (hK : IsClosed K) {g : Z × Y → ℝ} (hg : Continuous g)
    (y : Y) : IsClosed (argmaxSet K g y) := by
  have : argmaxSet K g y = K ∩ ⋂ z' ∈ K, {z | g (z', y) ≤ g (z, y)} := by
    ext z; simp [argmaxSet]
  rw [this]
  refine hK.inter (isClosed_biInter fun z' _ => isClosed_le ?_ ?_)
  · exact continuous_const
  · exact hg.comp (continuous_id.prodMk continuous_const)

-- A continuous objective has a maximiser on a nonempty closed set.
private theorem argmaxSet_nonempty {K : Set Z} (hK : IsClosed K) (hne : K.Nonempty) {g : Z × Y → ℝ}
    (hg : Continuous g) (y : Y) : (argmaxSet K g y).Nonempty := by
  obtain ⟨z, hz, hmax⟩ := hK.isCompact.exists_isMaxOn hne
    (hg.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact ⟨z, hz, fun z' hz' => hmax hz'⟩

-- The largest value of `h` over the maximisers is upper semicontinuous in `y`.
private theorem upperSemicontinuous_sSup_argmax {K : Set Z} (hK : IsClosed K) (hne : K.Nonempty)
    {g : Z × Y → ℝ} (hg : Continuous g) {h : Z → ℝ} (hh : Continuous h) :
    UpperSemicontinuous fun y => sSup (h '' argmaxSet K g y) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  set C : Set (Z × Y) := {q | q.1 ∈ K ∧ (∀ z' ∈ K, g (z', q.2) ≤ g q) ∧ c ≤ h q.1} with hC
  have hCc : IsClosed C := by
    have : C = (Prod.fst ⁻¹' K) ∩ (⋂ z' ∈ K, {q : Z × Y | g (z', q.2) ≤ g q}) ∩
        {q | c ≤ h q.1} := by
      ext q; simp [hC, and_assoc]
    rw [this]
    refine ((hK.preimage continuous_fst).inter
      (isClosed_biInter fun z' _ => isClosed_le ?_ hg)).inter
      (isClosed_le continuous_const (hh.comp continuous_fst))
    exact hg.comp (continuous_const.prodMk continuous_snd)
  have himage : (fun y => sSup (h '' argmaxSet K g y)) ⁻¹' Ici c = Prod.snd '' C := by
    ext y
    have hA := isClosed_argmaxSet hK hg y
    have hAne := argmaxSet_nonempty hK hne hg y
    have hcomp : IsCompact (h '' argmaxSet K g y) := (hA.isCompact).image hh
    simp only [mem_preimage, mem_Ici, mem_image, Prod.exists, exists_eq_right]
    constructor
    · intro hy
      obtain ⟨z, hz, hzs⟩ := hcomp.sSup_mem (hAne.image h)
      exact ⟨z, hz.1, hz.2, hzs ▸ hy⟩
    · rintro ⟨z, hzK, hzmax, hcz⟩
      exact hcz.trans (le_csSup hcomp.bddAbove ⟨z, ⟨hzK, hzmax⟩, rfl⟩)
  rw [himage]
  exact isClosedMap_snd_of_compactSpace C hCc

end USC

/-! ### δ-close priors -/

section Close

variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]

/-- **δ-close probability distributions on the types.** For a space $\Theta$ of types with a
distance $d$ and a σ-algebra, and a real $\delta$, two probability distributions $\pi$ and $\pi'$
on $\Theta$ are $\delta$-close if $\Theta$ can be partitioned into finitely many disjoint measurable
sets $S_1, \dots, S_r$ such that $d(\theta, \theta') < \delta$ whenever $\theta$ and $\theta'$
lie in the same $S_k$, and $\pi(S_k) = \pi'(S_k)$ for each $k$.

For $\delta \le 0$ no two distributions are $\delta$-close, since every type is at distance $0$
from itself. The Lean form is introduced here.

Source: as defined on the repository page [Optimal screening profit is continuous and robust to small type perturbations](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Economics/information-economics-and-contracts/screening/robust-multidimensional-screening/optimal-screening-profit-is-continuous-and-robust-to-small-type-perturbations.md),
which credits G. Carroll, "Robustness and separation in multidimensional screening",
*Econometrica* 85(2) (2017), 453–488, Section 4.1, Lemma 4.2, with the proof in the Appendix, and
Lemma 4.3, due to Madarász and Prat (2012) (not read; unverified). -/
def AreDeltaClose (δ : ℝ) (π π' : ProbabilityMeasure Θ) : Prop :=
  ∃ (r : ℕ) (S : Fin r → Set Θ), (∀ k, MeasurableSet (S k)) ∧ Pairwise (Disjoint on S) ∧
    (⋃ k, S k) = univ ∧ (∀ k, ∀ θ ∈ S k, ∀ θ' ∈ S k, dist θ θ' < δ) ∧ ∀ k, π (S k) = π' (S k)

-- Unfolds `AreDeltaClose` for use through the public API.
theorem areDeltaClose_iff {δ : ℝ} {π π' : ProbabilityMeasure Θ} :
    AreDeltaClose δ π π' ↔
      ∃ (r : ℕ) (S : Fin r → Set Θ), (∀ k, MeasurableSet (S k)) ∧ Pairwise (Disjoint on S) ∧
        (⋃ k, S k) = univ ∧ (∀ k, ∀ θ ∈ S k, ∀ θ' ∈ S k, dist θ θ' < δ) ∧
          ∀ k, π (S k) = π' (S k) :=
  Iff.rfl

omit [PseudoMetricSpace Θ] in
-- Comparing two integrals cell by cell over a finite partition with equal cell masses.
private theorem integral_sub_le_of_partition {π π' : ProbabilityMeasure Θ} {r : ℕ}
    {S : Fin r → Set Θ} (hS : ∀ k, MeasurableSet (S k)) (hdisj : Pairwise (Disjoint on S))
    (hcov : (⋃ k, S k) = univ)
    (hmass : ∀ k, π (S k) = π' (S k)) {f g : Θ → ℝ} (hf : Integrable f (π : Measure Θ))
    (hg : Integrable g (π' : Measure Θ)) (hgb : BddBelow (range g)) {c : ℝ}
    (hfg : ∀ k, ∀ θ ∈ S k, ∀ θ' ∈ S k, f θ - c ≤ g θ') :
    ∫ θ, f θ ∂(π : Measure Θ) - c ≤ ∫ θ, g θ ∂(π' : Measure Θ) := by
  have split : ∀ (μ : ProbabilityMeasure Θ) (φ : Θ → ℝ), Integrable φ (μ : Measure Θ) →
      ∫ θ, φ θ ∂(μ : Measure Θ) = ∑ k, ∫ θ in S k, φ θ ∂(μ : Measure Θ) := by
    intro μ φ hφ
    rw [← integral_iUnion_fintype hS hdisj fun k => hφ.integrableOn, hcov, setIntegral_univ]
  have hreal : ∀ k, (π : Measure Θ).real (S k) = (π' : Measure Θ).real (S k) := fun k => by
    simp only [measureReal_def]
    have := hmass k
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, this]
  have hcell : ∀ k, ∫ θ in S k, f θ ∂(π : Measure Θ) - c * (π : Measure Θ).real (S k) ≤
      ∫ θ in S k, g θ ∂(π' : Measure Θ) := by
    intro k
    rcases (S k).eq_empty_or_nonempty with he | ⟨θ₁, hθ₁⟩
    · simp [he]
    set a := ⨅ θ' : S k, g θ'
    have hbdd : BddBelow (range fun θ' : S k => g θ') := by
      obtain ⟨b, hb⟩ := hgb
      exact ⟨b, by rintro _ ⟨θ', rfl⟩; exact hb ⟨θ', rfl⟩⟩
    have hne : Nonempty (S k) := ⟨⟨θ₁, hθ₁⟩⟩
    have hga : ∀ θ' ∈ S k, a ≤ g θ' := fun θ' h => ciInf_le hbdd ⟨θ', h⟩
    have hfa : ∀ θ ∈ S k, f θ ≤ a + c := fun θ h => by
      have : f θ - c ≤ a := le_ciInf fun θ' => hfg k θ h θ' θ'.2
      linarith
    have h1 : a * (π' : Measure Θ).real (S k) ≤ ∫ θ in S k, g θ ∂(π' : Measure Θ) :=
      setIntegral_ge_of_const_le_real (hS k) (measure_ne_top _ _) hga hg.integrableOn
    have h2 : ∫ θ in S k, f θ ∂(π : Measure Θ) ≤ (a + c) * (π : Measure Θ).real (S k) := by
      calc ∫ θ in S k, f θ ∂(π : Measure Θ) ≤ ∫ θ in S k, (a + c) ∂(π : Measure Θ) :=
            setIntegral_mono_on hf.integrableOn (integrableOn_const (measure_ne_top _ _)) (hS k)
              hfa
        _ = (a + c) * (π : Measure Θ).real (S k) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hreal k] at h2 ⊢
    have e : (a + c) * (π' : Measure Θ).real (S k) =
        a * (π' : Measure Θ).real (S k) + c * (π' : Measure Θ).real (S k) := add_mul _ _ _
    linarith
  have hsum1 : ∑ k, (π : Measure Θ).real (S k) = 1 := by
    have := split π (fun _ => (1 : ℝ)) (integrable_const 1)
    simpa [setIntegral_const] using this.symm
  rw [split π f hf, split π' g hg]
  calc ∑ k, ∫ θ in S k, f θ ∂(π : Measure Θ) - c
      = ∑ k, (∫ θ in S k, f θ ∂(π : Measure Θ) - c * (π : Measure Θ).real (S k)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
    _ ≤ ∑ k, ∫ θ in S k, g θ ∂(π' : Measure Θ) := Finset.sum_le_sum fun k _ => hcell k

end Close

namespace ScreeningEnvironment

variable {Θ X : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (E : ScreeningEnvironment Θ X)

/-! ### Continuity of expected utility -/

-- The utility is continuous in the allocation.
private theorem continuous_utility_left (θ : Θ) : Continuous fun a => E.utility a θ := by
  obtain ⟨K, hK⟩ := E.exists_lipschitzWith
  exact hK.continuous.comp (continuous_id.prodMk continuous_const)

-- Expected utility is continuous in the random allocation, for weak convergence.
private theorem continuous_expectedUtility_left (θ : Θ) :
    Continuous fun p : ProbabilityMeasure X => E.expectedUtility p θ := by
  have := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨fun a => E.utility a θ, continuous_utility_left E θ⟩)
  simpa [ScreeningEnvironment.expectedUtility] using this

-- Expected utility is Lipschitz in the type, uniformly in the random allocation.
private theorem abs_expectedUtility_sub_le {K : ℝ≥0}
    (hK : LipschitzWith K fun q : X × Θ => E.utility q.1 q.2) (p : ProbabilityMeasure X)
    (θ θ' : Θ) : |E.expectedUtility p θ - E.expectedUtility p θ'| ≤ K * dist θ θ' := by
  have hb : ∀ a, |E.utility a θ - E.utility a θ'| ≤ K * dist θ θ' := fun a => by
    have := hK.dist_le_mul (a, θ) (a, θ')
    simpa [Prod.dist_eq, Real.dist_eq] using this
  have hint : ∀ θ₀ : Θ, Integrable (fun a => E.utility a θ₀) (p : Measure X) := fun θ₀ =>
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun a => E.utility a θ₀, continuous_utility_left E θ₀⟩).integrable _
  have h := norm_integral_le_of_norm_le_const (μ := (p : Measure X))
    (f := fun a => E.utility a θ - E.utility a θ') (C := K * dist θ θ')
    (Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hb a)
  rw [integral_sub (hint θ) (hint θ')] at h
  simpa [ScreeningEnvironment.expectedUtility, Real.norm_eq_abs] using h

-- Expected utility is jointly continuous.
private theorem continuous_expectedUtility :
    Continuous fun q : ProbabilityMeasure X × Θ => E.expectedUtility q.1 q.2 := by
  obtain ⟨K, hK⟩ := E.exists_lipschitzWith
  refine continuous_prod_of_continuous_lipschitzWith' _ K (fun p => ?_)
    (fun θ => continuous_expectedUtility_left E θ)
  refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
  rw [Real.dist_eq]
  exact abs_expectedUtility_sub_le E hK p θ θ'

/-! ### The discounted mechanism -/

-- The discounted mechanism: each type chooses, from the closure of the menu of `(x, t)`, an option
-- maximizing its utility at the prices `(1 - η) τ + η m`, with the largest payment among those.
private theorem exists_discounted_mechanism {x : Θ → ProbabilityMeasure X} {t : Θ → ℝ}
    (hxt : E.IsMechanism x t) {K : ℝ≥0} (hK : LipschitzWith K fun q : X × Θ => E.utility q.1 q.2)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {m : ℝ} (hm : ∀ θ, m ≤ t θ) :
    ∃ x' t', E.IsMechanism x' t' ∧
      ∀ θ θ', (1 - η) * (t θ - 2 * K * dist θ θ' / η) + η * m ≤ t' θ' := by
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · exact ⟨x, t, hxt, fun θ => (IsEmpty.false θ).elim⟩
  obtain ⟨C, hC⟩ := E.exists_abs_le_of_isMechanism hxt
  let Z := ProbabilityMeasure X × Icc (-C) C
  let item : Θ → Z := fun θ => (x θ, ⟨t θ, abs_le.1 (hC θ)⟩)
  let Ks : Set Z := closure (range item)
  have hKs : IsClosed Ks := isClosed_closure
  have hKne : Ks.Nonempty := ⟨item θ₀, subset_closure (mem_range_self θ₀)⟩
  let g : Z × Θ → ℝ := fun q => E.expectedUtility q.1.1 q.2 - (1 - η) * (q.1.2 : ℝ)
  have hg : Continuous g := by
    refine ((continuous_expectedUtility E).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  let hfun : Z → ℝ := fun z => (z.2 : ℝ)
  have hh : Continuous hfun := continuous_subtype_val.comp continuous_snd
  let A : Θ → Set Z := argmaxSet Ks g
  have hA : ∀ θ, IsCompact (A θ) := fun θ => (isClosed_argmaxSet hKs hg θ).isCompact
  have hAne : ∀ θ, (A θ).Nonempty := argmaxSet_nonempty hKs hKne hg
  let f : Θ → ℝ := fun θ => sSup (hfun '' A θ)
  have hfusc : UpperSemicontinuous f := upperSemicontinuous_sSup_argmax hKs hKne hg hh
  have hsel : ∀ θ, ∃ z ∈ A θ, hfun z = f θ := fun θ =>
    ((hA θ).image hh).sSup_mem ((hAne θ).image hfun)
  choose z hzA hzf using hsel
  -- every point of the closed menu obeys the original incentive constraint
  have hext : ∀ w ∈ Ks, ∀ θ,
      E.expectedUtility w.1 θ - (w.2 : ℝ) ≤ E.expectedUtility (x θ) θ - t θ := by
    intro w hw θ
    have hcl : IsClosed {w : Z | E.expectedUtility w.1 θ - (w.2 : ℝ) ≤
        E.expectedUtility (x θ) θ - t θ} :=
      isClosed_le (((continuous_expectedUtility_left E θ).comp continuous_fst).sub hh)
        continuous_const
    refine closure_minimal ?_ hcl hw
    rintro _ ⟨θ', rfl⟩
    exact hxt.2.1 θ θ'
  have hitem : ∀ θ, item θ ∈ Ks := fun θ => subset_closure (mem_range_self θ)
  refine ⟨fun θ => (z θ).1, fun θ => (1 - η) * f θ + η * m, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (measurable_const.mul hfusc.measurable).add measurable_const
  · intro θ θ'
    have h1 := (hzA θ).2 (z θ') (hzA θ').1
    have e1 : hfun (z θ') = f θ' := hzf θ'
    have e2 : hfun (z θ) = f θ := hzf θ
    simp only [g, hfun] at h1 e1 e2
    dsimp only
    rw [← e1, ← e2]
    linarith
  · intro θ
    have h1 := (hzA θ).2 (item θ) (hitem θ)
    have e2 : hfun (z θ) = f θ := hzf θ
    have hir := hxt.2.2 θ
    simp only [g, hfun, item] at h1 e2
    dsimp only
    rw [← e2]
    nlinarith [hm θ]
  · intro θ θ'
    have h1 := (hzA θ').2 (item θ) (hitem θ)
    have h2 := hext (z θ') (hzA θ').1 θ
    have e1 : hfun (z θ') = f θ' := hzf θ'
    have l1 := abs_le.1 (abs_expectedUtility_sub_le E hK (z θ').1 θ θ')
    have l2 := abs_le.1 (abs_expectedUtility_sub_le E hK (x θ) θ θ')
    simp only [g, hfun, item] at h1 h2 e1
    have key : η * t θ - 2 * K * dist θ θ' ≤ η * f θ' := by
      rw [← e1]; nlinarith
    have hτ : t θ - 2 * K * dist θ θ' / η ≤ f θ' := by
      have : η * (t θ - 2 * K * dist θ θ' / η) = η * t θ - 2 * K * dist θ θ' := by
        field_simp
      exact le_of_mul_le_mul_left (by rw [this]; exact key) hη0
    nlinarith

/-! ### Robustness to small type perturbations -/

-- IC keeps the payments of a mechanism within twice a utility bound of one another.
private theorem le_add_of_isMechanism {x : Θ → ProbabilityMeasure X} {t : Θ → ℝ}
    (hxt : E.IsMechanism x t) {M : ℝ} (hM : ∀ a θ, |E.utility a θ| ≤ M) (θ θ' : Θ) :
    t θ ≤ t θ' + 2 * M := by
  have hic := hxt.2.1 θ θ'
  have h1 := abs_le.1 (E.abs_expectedUtility_le hM (x θ') θ)
  have h2 := abs_le.1 (E.abs_expectedUtility_le hM (x θ) θ)
  linarith [h1.1, h2.2]

/-- **Screening mechanisms that are robust to small type perturbations.** Take a screening
environment with compact metric spaces $\Theta$ of types, with distance $d$, and $X$ of
allocations, with their Borel σ-algebras, and a utility $u(a, \theta)$ that is Lipschitz in the
pair. A mechanism $(x, t)$ assigns to each type $\theta$ a probability distribution $x(\theta)$
on the allocations and a payment $t(\theta)$, with $t$ measurable, such that
$Eu(x(\theta'), \theta) - t(\theta') \le Eu(x(\theta), \theta) - t(\theta)$ and
$Eu(x(\theta), \theta) - t(\theta) \ge 0$ for all types $\theta$ and $\theta'$, where
$Eu(p, \theta) = \int u(a, \theta)\,dp(a)$. Two probability distributions $\pi$ and $\pi'$ on the
types are $\delta$-close if $\Theta$ can be partitioned into finitely many disjoint measurable
sets $S_1, \dots, S_r$ such that $d(\theta, \theta') < \delta$ whenever $\theta$ and $\theta'$
lie in the same $S_k$, and $\pi(S_k) = \pi'(S_k)$ for each $k$. Then for every $\epsilon > 0$
there is $\delta > 0$ such that for every mechanism $(x, t)$ there is a mechanism
$(\tilde x, \tilde t)$ with $\tilde t(\theta') > t(\theta) - \epsilon$ whenever
$d(\theta, \theta') < \delta$, and $\int \tilde t\,d\pi' > \int t\,d\pi - \epsilon$ whenever
$\pi$ and $\pi'$ are $\delta$-close.

Source: Derived here from the [Optimal screening profit is continuous and robust to small type perturbations](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Economics/information-economics-and-contracts/screening/robust-multidimensional-screening/optimal-screening-profit-is-continuous-and-robust-to-small-type-perturbations.md),
which credits G. Carroll, "Robustness and separation in multidimensional screening",
*Econometrica* 85(2) (2017), 453–488, Section 4.1, Lemma 4.2, with the proof in the Appendix, and
Lemma 4.3, due to Madarász and Prat (2012) (not read; unverified). -/
theorem exists_robust_isMechanism {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x t, E.IsMechanism x t → ∃ x' t', E.IsMechanism x' t' ∧
      (∀ θ θ', dist θ θ' < δ → t θ - ε < t' θ') ∧
      ∀ π π' : ProbabilityMeasure Θ, AreDeltaClose δ π π' →
        ∫ θ, t θ ∂(π : Measure Θ) - ε < ∫ θ, t' θ ∂(π' : Measure Θ) := by
  obtain ⟨K, hK⟩ := E.exists_lipschitzWith
  obtain ⟨M₀, hM₀⟩ := E.exists_abs_utility_le
  set M := max M₀ 0 with hMdef
  have hM : ∀ a θ, |E.utility a θ| ≤ M := fun a θ => (hM₀ a θ).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set η := min 1 (ε / (16 * M + 1)) with hηdef
  have hη0 : 0 < η := lt_min one_pos (div_pos hε (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηM : 4 * M * η ≤ ε / 4 := by
    have h := min_le_right 1 (ε / (16 * M + 1))
    rw [← hηdef] at h
    have h16 : 0 < 16 * M + 1 := by linarith
    have : 4 * M * η ≤ 4 * M * (ε / (16 * M + 1)) := mul_le_mul_of_nonneg_left h (by linarith)
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ h16]
    nlinarith
  set δ := ε * η / (16 * K + 1) with hδdef
  have hK16 : (0 : ℝ) < 16 * K + 1 := by positivity
  refine ⟨δ, div_pos (mul_pos hε hη0) hK16, fun x t hxt => ?_⟩
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · refine ⟨x, t, hxt, fun θ => (IsEmpty.false θ).elim, fun π π' _ => ?_⟩
    have : ∀ μ : ProbabilityMeasure Θ, ∫ θ, t θ ∂(μ : Measure Θ) = 0 := fun μ => by
      simp [integral_of_isEmpty]
    rw [this, this]; linarith
  set m := t θ₀ - 2 * M with hmdef
  have hm : ∀ θ, m ≤ t θ := fun θ => by
    have := le_add_of_isMechanism E hxt hM θ₀ θ; linarith
  have hmW : ∀ θ, t θ - m ≤ 4 * M := fun θ => by
    have := le_add_of_isMechanism E hxt hM θ θ₀; linarith
  obtain ⟨x', t', hxt', hb⟩ := exists_discounted_mechanism E hxt hK hη0 hη1 hm
  -- the pointwise bound, with room to spare
  have hpt : ∀ θ θ', dist θ θ' < δ → t θ - ε / 2 < t' θ' := by
    intro θ θ' hd
    have hb' := hb θ θ'
    have hdK : 2 * (K : ℝ) * dist θ θ' / η ≤ ε / 8 := by
      rw [div_le_iff₀ hη0]
      have hd' : dist θ θ' ≤ δ := hd.le
      have : 2 * (K : ℝ) * dist θ θ' ≤ 2 * K * δ :=
        mul_le_mul_of_nonneg_left hd' (by positivity)
      refine this.trans ?_
      rw [hδdef, mul_div_assoc', div_le_iff₀ hK16]
      have hKnn : (0 : ℝ) ≤ K := K.2
      nlinarith [mul_pos hε hη0]
    have hdK0 : 0 ≤ 2 * (K : ℝ) * dist θ θ' / η := by positivity
    have e1 : (1 - η) * (t θ - 2 * K * dist θ θ' / η) + η * m =
        t θ - η * (t θ - m) - (1 - η) * (2 * K * dist θ θ' / η) := by ring
    have h1 : η * (t θ - m) ≤ 4 * M * η := by nlinarith [hmW θ, hm θ]
    have h2 : (1 - η) * (2 * (K : ℝ) * dist θ θ' / η) ≤ 2 * K * dist θ θ' / η := by
      nlinarith
    linarith
  refine ⟨x', t', hxt', fun θ θ' hd => by linarith [hpt θ θ' hd], ?_⟩
  rintro π π' ⟨r, S, hS, hdisj, hcov, hdiam, hmass⟩
  obtain ⟨C', hC'⟩ := E.exists_abs_le_of_isMechanism hxt'
  have hgb : BddBelow (range t') := ⟨-C', by rintro _ ⟨θ, rfl⟩; exact (abs_le.1 (hC' θ)).1⟩
  have := integral_sub_le_of_partition hS hdisj hcov hmass (E.integrable_of_isMechanism hxt _)
    (E.integrable_of_isMechanism hxt' _) hgb (c := ε / 2)
    fun k θ hθ θ' hθ' => (hpt θ θ' (hdiam k θ hθ θ' hθ')).le
  linarith

/-! ### Continuity of the optimal revenue -/

-- The ℓ¹ distance between the probabilities that two priors give to the types.
private noncomputable def massDist [Fintype Θ] (π π' : ProbabilityMeasure Θ) : ℝ :=
  ∑ θ, |(π' : Measure Θ).real {θ} - (π : Measure Θ).real {θ}|

-- With finitely many types, the expected payment of a mechanism moves by at most `2 M` times the
-- `ℓ¹` distance of the priors.
private theorem integral_le_add_massDist [Fintype Θ] {x : Θ → ProbabilityMeasure X} {t : Θ → ℝ}
    (hxt : E.IsMechanism x t) {M : ℝ} (hM : ∀ a θ, |E.utility a θ| ≤ M)
    (π π' : ProbabilityMeasure Θ) :
    ∫ θ, t θ ∂(π : Measure Θ) ≤ ∫ θ, t θ ∂(π' : Measure Θ) + 2 * M * massDist π π' := by
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · simp [integral_of_isEmpty, massDist]
  rw [integral_fintype (E.integrable_of_isMechanism hxt _),
    integral_fintype (E.integrable_of_isMechanism hxt _)]
  have hsum : ∀ μ : ProbabilityMeasure Θ, ∑ θ, (μ : Measure Θ).real {θ} = 1 := fun μ => by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have e : ∑ θ, (π : Measure Θ).real {θ} • t θ = ∑ θ, (π' : Measure Θ).real {θ} • t θ +
      ∑ θ, ((π : Measure Θ).real {θ} - (π' : Measure Θ).real {θ}) * (t θ - t θ₀) := by
    simp only [smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    ring
  rw [e, massDist, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun θ _ => ?_)
  have h1 := le_add_of_isMechanism E hxt hM θ θ₀
  have h2 := le_add_of_isMechanism E hxt hM θ₀ θ
  have habs : |t θ - t θ₀| ≤ 2 * M := abs_le.2 ⟨by linarith, by linarith⟩
  calc ((π : Measure Θ).real {θ} - (π' : Measure Θ).real {θ}) * (t θ - t θ₀)
      ≤ |((π : Measure Θ).real {θ} - (π' : Measure Θ).real {θ}) * (t θ - t θ₀)| := le_abs_self _
    _ = |(π' : Measure Θ).real {θ} - (π : Measure Θ).real {θ}| * |t θ - t θ₀| := by
        rw [abs_mul, abs_sub_comm]
    _ ≤ |(π' : Measure Θ).real {θ} - (π : Measure Θ).real {θ}| * (2 * M) :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = 2 * M * |(π' : Measure Θ).real {θ} - (π : Measure Θ).real {θ}| := mul_comm _ _

-- The same bound for the optimal revenue.
private theorem optimalRevenue_le_add_massDist [Fintype Θ] {M : ℝ} (hM : ∀ a θ, |E.utility a θ| ≤ M)
    (hM0 : 0 ≤ M) (π π' : ProbabilityMeasure Θ) :
    E.optimalRevenue π ≤ E.optimalRevenue π' + 2 * M * massDist π π' := by
  have hL : 0 ≤ massDist π π' := Finset.sum_nonneg fun θ _ => abs_nonneg _
  by_cases hex : ∃ x t, E.IsMechanism x t
  · obtain ⟨x₀, t₀, h₀⟩ := hex
    refine csSup_le ⟨_, x₀, t₀, h₀, rfl⟩ ?_
    rintro r ⟨x, t, hxt, rfl⟩
    have := E.integral_le_optimalRevenue hxt π'
    have := integral_le_add_massDist E hxt hM π π'
    linarith
  · have hempty : ∀ μ : ProbabilityMeasure Θ,
        {r | ∃ x t, E.IsMechanism x t ∧ ∫ θ, t θ ∂(μ : Measure Θ) = r} = ∅ := fun μ =>
      Set.eq_empty_iff_forall_notMem.2 fun r ⟨x, t, hxt, _⟩ => hex ⟨x, t, hxt⟩
    simp only [ScreeningEnvironment.optimalRevenue, hempty, Real.sSup_empty, zero_add]
    positivity

/-- **Optimal screening revenue is continuous in the prior.** Take a screening environment with a
finite metric space $\Theta$ of types and a compact metric space $X$ of allocations, with their
Borel σ-algebras, and a utility $u(a, \theta)$ that is Lipschitz in the pair. A mechanism
$(x, t)$ assigns to each type $\theta$ a probability distribution $x(\theta)$ on the allocations
and a payment $t(\theta)$, with $t$ measurable, such that
$Eu(x(\theta'), \theta) - t(\theta') \le Eu(x(\theta), \theta) - t(\theta)$ and
$Eu(x(\theta), \theta) - t(\theta) \ge 0$ for all types $\theta$ and $\theta'$, where
$Eu(p, \theta) = \int u(a, \theta)\,dp(a)$. For a probability distribution $\pi$ on the types, the
optimal revenue $R^\ast(\pi)$ is the supremum of the expected payments $\int t\,d\pi$ over the
mechanisms, and $0$ when there is none. Then $R^\ast$ is a continuous function of $\pi$, for the
topology of weak convergence of probability distributions.

The allocation space need not be finite.

Source: derived here, as a generalisation of the theorem on the [Optimal screening profit is continuous and robust to small type perturbations](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Economics/information-economics-and-contracts/screening/robust-multidimensional-screening/optimal-screening-profit-is-continuous-and-robust-to-small-type-perturbations.md),
which credits G. Carroll, "Robustness and separation in multidimensional screening",
*Econometrica* 85(2) (2017), 453–488, Section 4.1, Lemma 4.2, with the proof in the Appendix, and
Lemma 4.3, due to Madarász and Prat (2012) (not read; unverified). -/
theorem continuous_optimalRevenue [Finite Θ] : Continuous E.optimalRevenue := by
  have := Fintype.ofFinite Θ
  obtain ⟨M₀, hM₀⟩ := E.exists_abs_utility_le
  have hM : ∀ a θ, |E.utility a θ| ≤ max M₀ 0 := fun a θ => (hM₀ a θ).trans (le_max_left _ _)
  have hM0 : 0 ≤ max M₀ 0 := le_max_right _ _
  have hsingle : ∀ θ : Θ, Continuous fun μ : ProbabilityMeasure Θ => (μ : Measure Θ).real {θ} := by
    intro θ
    have := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact
        ⟨({θ} : Set Θ).indicator (1 : Θ → ℝ), continuous_of_discreteTopology⟩)
    refine this.congr fun μ => ?_
    simp [integral_indicator_one (measurableSet_singleton θ)]
  rw [continuous_iff_continuousAt]
  intro π
  have hLc : Continuous fun π' => massDist π π' :=
    continuous_finsetSum _ fun θ _ => ((hsingle θ).sub continuous_const).abs
  have hL0 : Tendsto (fun π' => massDist π π') (𝓝 π) (𝓝 0) := by
    have := hLc.tendsto π
    simpa [massDist] using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun π' => ?_)
    (by simpa using hL0.const_mul (2 * max M₀ 0)))
  have h1 := optimalRevenue_le_add_massDist E hM hM0 π' π
  have h2 := optimalRevenue_le_add_massDist E hM hM0 π π'
  have hsym : massDist π' π = massDist π π' := by
    simp only [massDist]; exact Finset.sum_congr rfl fun θ _ => abs_sub_comm _ _
  rw [hsym] at h1
  rw [Real.dist_eq, abs_le']
  constructor <;> linarith

end ScreeningEnvironment

end Domains.Economics.MechanismDesign.RobustScreening
