/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Mixture

/-!
# The universal coalescent tree of generalized logistic branching

Assume `IsGeneralizedLogistic Λ Λinf T` and sample `m > 0` individuals uniformly without
replacement at `T κ`, conditional on at least `m` being alive. Observe them at strictly
increasing times starting at zero. For a sequence of partitions of the sample starting
with one block and refining at each step, the conditional probability of that history
converges to `limitTreeProb Λinf t γ` as `κ` tends to infinity.

The proof compares descendant frequencies with the intrinsic process, removes the
normalization by the total family mass using a gamma integral, and evaluates the remaining
expectation backwards, one partition refinement at a time.

## References

* D. Cheek, *The coalescent tree of a Markov branching process with generalised logistic
  growth*, J. Math. Biol. 84 (2022), article 33, §§2–3, Theorem 3.3 and (1)
  (not read; unverified).
* S. Johnston, *The genealogy of Galton–Watson trees*, Electron. J. Probab. 24 (2019),
  paper no. 94, Theorem 3.5 (not read; unverified).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open ProbabilityTheory.SizeDependentBranching
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching.Splitting

local notation "Pop" => Finset (List ℕ)
local notation "Part" m => Finpartition (Finset.univ : Finset (Fin m))
variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable (h : IsGeneralizedLogistic Λ ρ T) {M : Steps → ℝ}
variable {m r : ℕ} {t : Fin (r + 1) → ℝ≥0} {γ : Fin (r + 1) → Part m}
local notation "L" => (fun _ : ℕ ↦ ρ)
local notation "P" => stepLaw L
local notation "c" => Real.exp (-(growthRate ρ * t (Fin.last r)))

private noncomputable def integrand (ρ : ℕ → ℝ≥0) (t : Fin (r + 1) → ℝ≥0)
    (γ : Fin (r + 1) → Part m) (v : ℝ) :=
  (-1 : ℝ) ^ m * Real.exp (-(m * growthRate ρ * t (Fin.last r))) *
    (v ^ (m - 1) / (m - 1).factorial *
      (∏ i : Fin r, ∏ b ∈ (γ i.castSucc).parts,
        iteratedDeriv (blockCount (γ i.succ) b) (sizePGF ρ (t i.succ - t i.castSucc))
          (laplaceLimit ρ (Real.exp (-(growthRate ρ * t i.succ)) * v))) *
      ∏ b ∈ (γ (Fin.last r)).parts, iteratedDeriv b.card (laplaceLimit ρ)
        (Real.exp (-(growthRate ρ * t (Fin.last r))) * v))

include h

private lemma mean_integrand (he : M =ᵐ[P] martingaleLimit ρ) (hM : Measurable M)
    (hm : 0 < m) (ht0 : t 0 = 0) (ht : StrictMono t)
    (hγ0 : γ 0 = ⊤) (hγ : ∀ i : Fin r, γ i.succ ≤ γ i.castSucc) {v : ℝ} (hv : 0 < v) :
    0 ≤ integrand ρ t γ v ∧
      ENNReal.ofReal (integrand ρ t γ v) =
        ∫⁻ ω, meanDensity ρ M (population L ω ∘ t) γ c v ∂P := by
  let D := fun i : Fin r ↦ fun b : Finset (Fin m) ↦
    iteratedDeriv (blockCount (γ i.succ) b) (sizePGF ρ (t i.succ - t i.castSucc))
      (laplaceLimit ρ (Real.exp (-(growthRate ρ * t i.succ)) * v))
  let H := fun b : Finset (Fin m) ↦ iteratedDeriv b.card (laplaceLimit ρ) (c * v)
  let G := fun b : Finset (Fin m) ↦ (-1 : ℝ) ^ b.card * H b
  let J := fun i : Fin r ↦ ∏ b ∈ (γ i.castSucc).parts, D i b
  let a := c ^ m * (v ^ (m - 1) / (m - 1).factorial)
  have hd (i b) : 0 ≤ D i b :=
    (sizePGF_deriv _ _ (laplace_mem h (mul_pos (Real.exp_pos _) hv))).1
  have hj (i) : 0 ≤ J i := prod_nonneg fun b _ ↦ hd i b
  have hg (b) : 0 ≤ G b := tilted_nonneg h (mul_pos (Real.exp_pos _) hv) _
  have ha : 0 ≤ a := by unfold a; positivity
  have hsign : (∏ b ∈ (γ (Fin.last r)).parts, G b) =
      (-1 : ℝ) ^ m * ∏ b ∈ (γ (Fin.last r)).parts, H b := by
    unfold G
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, Finpartition.sum_card_parts, card_univ,
      Fintype.card_fin]
  have hscale : Real.exp (-(m * growthRate ρ * t (Fin.last r))) = c ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hf : integrand ρ t γ v = a * ((∏ i, J i) * ∏ b ∈ (γ (Fin.last r)).parts, G b) := by
    rw [hsign, integrand, hscale]
    unfold J D H a
    ring
  have hJ := prod_nonneg (s := univ) fun i _ ↦ hj i
  rw [hf]
  refine ⟨mul_nonneg ha (mul_nonneg hJ (prod_nonneg fun b _ ↦ hg b)), ?_⟩
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hJ, ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ hj i)]
  have hp : (∏ i, ENNReal.ofReal (J i)) =
      ∫⁻ ω, score (population L ω (t (Fin.last r))) (population L ω ∘ t) γ
        (ENNReal.ofReal (laplaceLimit ρ (c * v))) ∂P := by
    rw [expected_score h hm ht0 ht hγ0 hγ hv]
    exact prod_congr rfl fun i _ ↦ ENNReal.ofReal_prod_of_nonneg fun b _ ↦ hd i b
  rw [hp, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_root h] with ω hw
  rw [ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ hg b)]
  exact (meanDensity_eq (population L ω ∘ t) γ h he hM (hw _).2 (Real.exp_pos _) hv).symm

private lemma terminal_eq_limit (he : M =ᵐ[P] martingaleLimit ρ) (hM : Measurable M)
    (hm : 0 < m) (ht0 : t 0 = 0) (ht : StrictMono t)
    (hγ0 : γ 0 = ⊤) (hγ : ∀ i : Fin r, γ i.succ ≤ γ i.castSucc) :
    (∫⁻ ω, terminalWeight ρ M (population L ω ∘ t) γ ∂P).toReal = limitTreeProb ρ t γ := by
  let f := fun ω v ↦ meanDensity ρ M (population L ω ∘ t) γ c v
  have hmX : Measurable (fun ω i ↦ population L ω (t i)) :=
    Measurable.of_eval fun i ↦ measurable_population L (measurable_const (a := t i))
  have hd : Measurable (fun p : (Fin (r + 1) → Pop) × ℝ ↦ meanDensity ρ M p.1 γ c p.2) :=
    measurable_from_prod_countable_right fun X ↦ measurable_meanDensity X γ hM c
  have hf : Measurable (Function.uncurry f) :=
    hd.comp ((hmX.comp measurable_fst).prodMk measurable_snd)
  have heq : (∫⁻ ω, terminalWeight ρ M (population L ω ∘ t) γ ∂P) =
      ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ ω, f ω v ∂P :=
    (lintegral_congr fun ω ↦ terminalWeight_eq (population L ω ∘ t) γ h hM he hm
      (show 0 < c from Real.exp_pos _)).trans (lintegral_lintegral_swap hf.aemeasurable)
  have hi : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ integrand ρ t γ v ∧
      ENNReal.ofReal (integrand ρ t γ v) = ∫⁻ ω, f ω v ∂P :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ mean_integrand h he hM hm ht0 ht hγ0 hγ hv
  have hmi : AEStronglyMeasurable (integrand ρ t γ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hl : Measurable (fun v ↦ ∫⁻ ω, f ω v ∂P) := hf.lintegral_prod_left'
    refine hl.ennreal_toReal.aestronglyMeasurable.congr (hi.mono fun v hv ↦ ?_)
    exact (congrArg ENNReal.toReal hv.2.symm).trans (ENNReal.toReal_ofReal hv.1)
  have hi' := integral_eq_lintegral_of_nonneg_ae (hi.mono fun _ hv ↦ hv.1) hmi
  rw [heq, ← lintegral_congr_ae (hi.mono fun _ hv ↦ hv.2), ← hi', limitTreeProb,
    laplaceAtTop_eq_zero h, sub_zero, div_one, ← integral_const_mul]
  rfl

end ProbabilityTheory.SizeDependentBranching.Splitting

open ProbabilityTheory.SizeDependentBranching.Splitting

namespace WantedExt.Probability.BranchingProcess.GeneralizedLogisticCoalescentWanted

/-- **Universal coalescent tree of generalized logistic branching** (Cheek 2022, Theorem 3.3).
For each `κ`, let a population start from one individual and, while it has `n ≥ 1` individuals,
let each of them be replaced by `i` offspring at rate `Λ κ n i` (`population (Λ κ)`, under the
law `stepLaw (Λ κ)` of its driving steps), and let `T κ` be a sampling time. Assume Cheek's
assumptions `IsGeneralizedLogistic Λ Λinf T`:

* `sup_{κ, n ≥ 1} ∑ i, i ^ 2 * Λ κ n i < ∞`;
* the intrinsic rates `Λinf` have growth rate `∑ i, (i - 1) * Λinf i > 0`, and
  `sup_{1 ≤ n ≤ nκ κ} ∑ i, |Λ κ n i - Λinf i| → 0` for some `nκ κ → ∞`;
* each `T κ` is a positive stopping time for the σ-algebras generated by the population up to
  each time, and `P(T κ ≤ t) → 0` for every `t`;
* for some `α ∈ (0, 1)` and `c > 0`, with probability tending to `1`, at every time `t ≤ T κ` the
  population is alive and its growth rate `∑ i, (i - 1) * Λ κ N i`, at its size `N`, is at least
  `c / N ^ α`.

Let `m ≥ 1`, let `0 = t 0 < t 1 < ⋯ < t r` be times, and let `γ 0, …, γ r` be partitions of
`Fin m` with `γ 0 = ⊤` (one block) and each `γ (i + 1)` refining `γ i`. On the event that at least
`m` individuals are alive at time `T κ`, sample `m` of them uniformly without replacement, and
let `π_κ(t)` be the partition of the sample by common ancestors alive at time `t`
(`ancestralPartition`). Then, as `κ → ∞`, the probability that `π_κ(t k) = γ k` for every `k`
given that event, the integral of `sampleTreeProb` against the law of the steps conditioned on
`{m ≤ size (Λ κ) ω (T κ ω)}`, tends to Johnston's expression `limitTreeProb Λinf t γ`, built
from the density-independent process with rates `Λinf`. -/
theorem tendsto_sampleTreeProb_limitTreeProb {Λ : ℕ → ℕ → ℕ → ℝ≥0} {Λinf : ℕ → ℝ≥0}
    {T : ℕ → Steps → ℝ≥0} (h : IsGeneralizedLogistic Λ Λinf T) {m : ℕ} (hm : 0 < m) {r : ℕ}
    {t : Fin (r + 1) → ℝ≥0} (ht0 : t 0 = 0) (ht : StrictMono t)
    {γ : Fin (r + 1) → Finpartition (Finset.univ : Finset (Fin m))} (hγ0 : γ 0 = ⊤)
    (hγ : ∀ i : Fin r, γ i.succ ≤ γ i.castSucc) :
    Tendsto (fun κ ↦ ∫ ω, sampleTreeProb (population (Λ κ) ω) (T κ ω) t γ
        ∂(stepLaw (Λ κ))[|{ω | m ≤ size (Λ κ) ω (T κ ω)}])
      atTop (𝓝 (limitTreeProb Λinf t γ)) := by
  have hM := h.aemeasurable_martingaleLimit
  rw [← terminal_eq_limit h hM.ae_eq_mk.symm hM.measurable_mk hm ht0 ht hγ0 hγ]
  exact tendsto_terminalWeight γ h hM.ae_eq_mk.symm ht.monotone

end WantedExt.Probability.BranchingProcess.GeneralizedLogisticCoalescentWanted
