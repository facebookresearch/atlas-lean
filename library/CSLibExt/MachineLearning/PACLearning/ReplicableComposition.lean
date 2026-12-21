/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.CoordinateBlocks
import Mathlib.Probability.Kernel.Composition.Lemmas
public import CSLibExt.MachineLearning.PACLearning.ReplicableAlgorithms
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Adaptive composition of replicable algorithms

Suppose `k` algorithms run one after another, each picked after seeing what the earlier ones
returned, each working on a fresh block of samples with a seed of its own that both runs share,
and each `ρ`-replicable. Then the record of all their outputs is replicable with a parameter of
order `kρ`. The precise form
proved here gives stage `n` its own sample size `m n`, seed space `Ω n`, and replicability
bound `ρ n`: stage `n` is a Markov kernel jointly measurable in the transcript of the earlier
stages, its own seed, and its own sample block, and the adaptive composite of the first `k`
stages, on the sum of their sample sizes with the product seed law, is `(∑ n < k, ρ n)`-replicable
for the full transcript. For uniform `ρ` the bound is `kρ`, matching the `O(kρ)` transcript
bound.

The joint kernel is the measurable-choice formalization of "chosen in view of the earlier
outputs". Splitting the samples into independent i.i.d. blocks, the independence of the stages'
shared seeds, and the union bound over the `k` disagreement events (at some stage the earlier
outputs agree and the current algorithm disagrees) give the finite-horizon sum.

* M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar and
  J. Sorrell, *Stability is Stable: Connections between Replicability, Privacy, and Adaptive
  Generalization*, Proceedings of the 55th Annual ACM Symposium on Theory of Computing
  (STOC), 2023, Section 1.4, item 3 (<https://arxiv.org/abs/2303.12921>).
* R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*,
  Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2022,
  Lemma A.7 of arXiv version 1 (<https://arxiv.org/abs/2201.08430v1>).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uY uΩ

/-- **Measurable equality on products.** The diagonal of a product space is measurable when
both factors have measurable equality: equality of pairs is the conjunction of the component
equalities, each the preimage of a factor diagonal under a measurable coordinate projection. -/
instance measurableEq_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq α] [MeasurableEq β] : MeasurableEq (α × β) := by
  refine ⟨?_⟩
  have hα : MeasurableSet {p : (α × β) × (α × β) | p.1.1 = p.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)
  have hβ : MeasurableSet {p : (α × β) × (α × β) | p.1.2 = p.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  have hset : Set.diagonal (α × β) =
      {p : (α × β) × (α × β) | p.1.1 = p.2.1} ∩
        {p : (α × β) × (α × β) | p.1.2 = p.2.2} :=
    Set.ext fun p => Set.mem_diagonal_iff.trans Prod.ext_iff
  rw [hset]
  exact hα.inter hβ

/-- **Second-stage algorithm at a fixed first-stage output.** For a joint second-stage kernel
`κ₂`, measurable in the first output, the seed, and the sample together, and an independent
seed law `π₂`, this is the `m₂`-sample algorithm run when the first stage outputs `a`. -/
noncomputable def secondStage
    {X Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₂ : ℕ}
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) [IsMarkovKernel κ₂]
    (π₂ : ProbabilityMeasure Ω₂) (a : Y₁) : SeededSampleAlgorithm X Ω₂ Y₂ m₂ :=
  { seedLaw := π₂
    outputKernel := κ₂.comap (fun x : Ω₂ × (Fin m₂ → X) => (a, x)) measurable_prodMk_left }

/-- **Adaptive two-stage composite kernel (pair output).** Run `A₁` on the first seed
component and the first `m₁` samples, then the second stage on the second seed component,
the remaining `m₂` samples, and the first output, reporting the transcript pair. -/
noncomputable def adaptiveCompPairKernel
    {X Ω₁ Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ m₂ : ℕ}
    (A₁ : SeededSampleAlgorithm X Ω₁ Y₁ m₁)
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) :
    Kernel ((Ω₁ × Ω₂) × (Fin (m₁ + m₂) → X)) (Y₁ × Y₂) :=
  (A₁.outputKernel.comap
    (fun w : (Ω₁ × Ω₂) × (Fin (m₁ + m₂) → X) =>
      (w.1.1, fun i : Fin m₁ => w.2 (Fin.castAdd m₂ i)))
    (by measurability)).compProd
    (κ₂.comap
      (fun p : ((Ω₁ × Ω₂) × (Fin (m₁ + m₂) → X)) × Y₁ =>
        (p.2, p.1.1.2, fun j : Fin m₂ => p.1.2 (Fin.natAdd m₁ j)))
      (by measurability))

/-- **Normalization of the adaptive composite kernel.** The two-stage pair kernel gives a
probability measure on transcripts at every seed and sample. -/
instance isMarkovKernel_adaptiveCompPairKernel
    {X Ω₁ Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ m₂ : ℕ}
    (A₁ : SeededSampleAlgorithm X Ω₁ Y₁ m₁)
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) [IsMarkovKernel κ₂] :
    IsMarkovKernel (adaptiveCompPairKernel A₁ κ₂) := by
  unfold adaptiveCompPairKernel
  infer_instance

/-- **Adaptive two-stage composition (pair output).** Run `A₁` on the first `m₁` of `m₁ + m₂`
samples and the second stage `κ₂` on the remaining `m₂`, with the independent seed law `π₂`,
reporting the transcript pair. The seed law is the product of the stages' seed laws. -/
noncomputable def adaptiveCompPair
    {X Ω₁ Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ m₂ : ℕ}
    (A₁ : SeededSampleAlgorithm X Ω₁ Y₁ m₁)
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) [IsMarkovKernel κ₂]
    (π₂ : ProbabilityMeasure Ω₂) :
    SeededSampleAlgorithm X (Ω₁ × Ω₂) (Y₁ × Y₂) (m₁ + m₂) :=
  { seedLaw := ((A₁.seedLaw : Measure Ω₁).prod (π₂ : Measure Ω₂)).toProbabilityMeasure
    outputKernel := adaptiveCompPairKernel A₁ κ₂ }

/-- **Transcript of the first `k` stages.** The outputs of stages `0, …, k - 1` as nested
pairs, with the empty transcript `PUnit` at `k = 0`. Stage `n` takes values in `Y n`. -/
def transcript (Y : ℕ → Type uY) : ℕ → Type uY
  | 0 => PUnit
  | k + 1 => transcript Y k × Y k

/-- **Seed space of the first `k` stages.** Nested pairs of the stages' seed spaces, with
`PUnit` at `k = 0`. The composite draws its seed from the product of the stages' seed laws. -/
def compSeed (Ω : ℕ → Type uΩ) : ℕ → Type uΩ
  | 0 => PUnit
  | k + 1 => compSeed Ω k × Ω k

/-- **Sample count of the first `k` stages.** The sum of the stages' sample sizes; the
composite of the first `k` stages runs on this many i.i.d. samples, split into consecutive
blocks, one per stage. -/
def sampleSize (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sampleSize m k + m k

-- Keep the existing public name of this recursive measurable-space instance.
/-- **Product structure on transcripts.** Transcripts inherit a measurable space from the
stages' output spaces. -/
@[nolint defsWithUnderscore]
instance measurableSpace_transcript (Y : ℕ → Type uY) [∀ n, MeasurableSpace (Y n)] :
    ∀ k, MeasurableSpace (transcript Y k)
  | 0 => (inferInstance : MeasurableSpace PUnit)
  | k + 1 =>
    @Prod.instMeasurableSpace (transcript Y k) (Y k) (measurableSpace_transcript Y k)
      inferInstance

-- Keep the existing public name of this recursive measurable-space instance.
/-- **Product structure on composite seeds.** Composite seeds inherit a measurable space from
the stages' seed spaces. -/
@[nolint defsWithUnderscore]
instance measurableSpace_compSeed (Ω : ℕ → Type uΩ) [∀ n, MeasurableSpace (Ω n)] :
    ∀ k, MeasurableSpace (compSeed Ω k)
  | 0 => (inferInstance : MeasurableSpace PUnit)
  | k + 1 =>
    @Prod.instMeasurableSpace (compSeed Ω k) (Ω k) (measurableSpace_compSeed Ω k)
      inferInstance

/-- **Measurable equality on transcripts.** Transcripts inherit measurable equality from the
stages' output spaces. -/
instance measurableEq_transcript (Y : ℕ → Type uY) [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableEq (Y n)] : ∀ k, MeasurableEq (transcript Y k) :=
  fun k => Nat.rec (motive := fun k => MeasurableEq (transcript Y k))
    (inferInstance : MeasurableEq PUnit)
    (fun k ih =>
      @measurableEq_prod (transcript Y k) (Y k) (measurableSpace_transcript Y k)
        inferInstance ih inferInstance)
    k

/-- **Empty adaptive composite.** The zero-stage algorithm: both the seed and the (empty)
transcript are trivial, with Dirac laws. -/
noncomputable def emptyComposite {X : Type*} [MeasurableSpace X] :
    SeededSampleAlgorithm X PUnit PUnit 0 where
  seedLaw := (Measure.dirac PUnit.unit).toProbabilityMeasure
  outputKernel := Kernel.const _ (Measure.dirac PUnit.unit)

/-- **Adaptive composite of the first `k` stages.** Stage `n` runs on the `n`th sample block
with the `n`th seed component, in view of the transcript of the earlier stages; the seed law
is the product of the stages' seed laws and the output is the full transcript. The composite
of `k + 1` stages appends stage `k` to the `k`-stage composite by `adaptiveCompPair`. -/
noncomputable def adaptiveComp {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type uY} [∀ n, MeasurableSpace (Y n)]
    {Ω : ℕ → Type uΩ} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    (κ : ∀ n, Kernel (transcript Y n × (Ω n × (Fin (m n) → X))) (Y n))
    [∀ n, IsMarkovKernel (κ n)] (π : ∀ n, ProbabilityMeasure (Ω n)) :
    ∀ k, SeededSampleAlgorithm X (compSeed Ω k) (transcript Y k) (sampleSize m k)
  | 0 => emptyComposite
  | k + 1 => adaptiveCompPair (adaptiveComp κ π k) (κ k) (π k)

/-- **Cumulative replicability bound.** The sum of the first `k` stages' replicability bounds;
for uniform `ρ` this is `k • ρ`. -/
def boundSum (ρ : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => boundSum ρ k + ρ k


/-- **The cumulative disagreement budget is the finite sum of stage budgets.**
For $k$ stages with respective bounds $r_0,\ldots,r_{k-1}$, the recursive budget is
$\sum_{j<k} r_j$, including zero when there are no stages.

Source: Bun et al., [*Stability is Stable*, §1.4, item 3, p. 12](https://arxiv.org/pdf/2303.12921v2#page=12),
for the uniform-budget composition order. The heterogeneous sum here unfolds the recursion. -/
theorem boundSum_eq_sum (ρ : ℕ → ℝ≥0∞) (k : ℕ) : boundSum ρ k = ∑ j ∈ Finset.range k, ρ j := by
  induction k with
  | zero => simp [boundSum]
  | succ k ih => rw [boundSum, ih, Finset.sum_range_succ]

section PairLaw
variable {X U V A B : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace A] [MeasurableSpace B] {m n : ℕ}
variable (F : SeededSampleAlgorithm X U A m)
  (K : Kernel (A × (V × (Fin n → X))) B) [IsMarkovKernel K]
  (π : ProbabilityMeasure V) (D : ProbabilityMeasure X)

private noncomputable abbrev samples (D : ProbabilityMeasure X) (n : ℕ) :=
  Measure.pi fun _ : Fin n ↦ (D : Measure X)

private theorem split_samples {m n : ℕ} (g : (Fin (m + n) → X) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂samples D (m + n) =
      ∫⁻ x, ∫⁻ y, g (Fin.append x y) ∂samples D n ∂samples D m := by
  let _ : MeasureSpace X := ⟨(D : Measure X)⟩
  let _ : IsProbabilityMeasure (volume : Measure X) :=
    inferInstanceAs (IsProbabilityMeasure (D : Measure X))
  exact lintegral_finAppend m n hg

private noncomputable def stageKernel : Kernel (A × V) B :=
  (K.comap (fun p : (A × V) × (Fin n → X) ↦ (p.1.1, p.1.2, p.2)) (by fun_prop)) ∘ₖ
    (Kernel.id ×ₖ Kernel.const (A × V) (samples D n))

private instance : IsMarkovKernel (stageKernel K D) := by unfold stageKernel; infer_instance

private theorem stage_apply (a : A) (v : V) : stageKernel K D (a, v) =
    (secondStage K π a).outputLawGivenSeed D v := by
  rw [outputLawGivenSeed_apply, stageKernel, Kernel.comp_apply, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hs) measurable_prodMk_left]
  rfl

-- Average the disjoint sample blocks separately before coupling two runs. The second-stage
-- seed is kept fixed here; it does not reveal anything about the earlier transcript.
private theorem conditional_pair (u : U) (v : V) :
    (adaptiveCompPair F K π).outputLawGivenSeed D (u, v) =
      (F.outputLawGivenSeed D u) ⊗ₘ ((stageKernel K D).sectL v) := by
  ext s hs
  rw [outputLawGivenSeed_apply, Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    Measure.compProd_apply hs, F.outputLawGivenSeed_apply, Measure.lintegral_bind
      (Kernel.measurable _).aemeasurable (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  rw [split_samples D _ (Kernel.measurable_coe _ hs)]
  apply lintegral_congr; intro x
  have expand (y : Fin n → X) :
      (adaptiveCompPair F K π).outputKernel.sectR (u, v) (Fin.append x y) s =
        ∫⁻ a, K (a, v, y) (Prod.mk a ⁻¹' s) ∂F.outputKernel (u,x) := by
    change adaptiveCompPairKernel F K ((u, v), Fin.append x y) s = _
    rw [adaptiveCompPairKernel, Kernel.compProd_apply hs]
    simp only [Kernel.comap_apply, Fin.append_left, Fin.append_right]
  simp_rw [expand]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr; intro a
    rw [Kernel.sectL_apply, stage_apply K π D, outputLawGivenSeed_apply,
      Measure.bind_apply (measurable_prodMk_left hs) (Kernel.measurable _).aemeasurable]
    rfl
  · apply Measurable.aemeasurable
    let J := K.comap (fun p : (Fin n → X) × A ↦ (p.2, v, p.1)) (by fun_prop)
    change Measurable (fun p : (Fin n → X) × A ↦ J p (Prod.mk p.2 ⁻¹' s))
    exact Kernel.measurable_kernel_prodMk_left (κ := J)
      ((measurable_fst.snd.prodMk measurable_snd) hs)


private abbrev disagree (Z : Type*) := {p : Z × Z | p.1 ≠ p.2}

private theorem measurable_disagree (Z : Type*) [MeasurableSpace Z] [MeasurableEq Z] :
    MeasurableSet (disagree Z) := (measurableSet_eq_fun measurable_fst measurable_snd).compl

private theorem pair_bind {C H : Type*} [MeasurableSpace C] [MeasurableSpace H]
    (μ : Measure C) [IsProbabilityMeasure μ] (Q : Kernel C H) [IsMarkovKernel Q] :
    (Q ∘ₘ μ).prod (Q ∘ₘ μ) = (Q ∥ₖ Q) ∘ₘ (μ.prod μ) := by
  rw [Measure.prod_comp_left, Measure.prod_comp_right, Measure.comp_assoc,
    Kernel.parallelComp_id_right_comp_parallelComp, Kernel.comp_id]

variable [MeasurableEq A] [MeasurableEq B]

private theorem row_disagree [DecidableEq A] (μ : Measure A) [IsProbabilityMeasure μ]
    (J : Kernel A B) [IsMarkovKernel J] :
    ((μ ⊗ₘ J).prod (μ ⊗ₘ J)) (disagree (A × B)) =
      ∫⁻ p : A × A, (if p.1 = p.2 then ((J p.1).prod (J p.1)) (disagree B) else 1)
        ∂μ.prod μ := by
  classical
  rw [Measure.compProd_eq_comp_prod, pair_bind,
    Measure.bind_apply (measurable_disagree _) (Kernel.measurable _).aemeasurable]
  apply lintegral_congr; rintro ⟨a, c⟩
  rw [Kernel.parallelComp_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left,
    Measure.map_apply (measurable_prodMk_left.prodMap measurable_prodMk_left)
      (measurable_disagree _)]
  by_cases e : a = c
  · subst c
    have same : Prod.map (Prod.mk a) (Prod.mk a) ⁻¹' disagree (A × B) = disagree B := by
      ext p; simp [disagree]
    simp [same]
  · rw [ite_eq_right e]
    have all : Prod.map (Prod.mk a) (Prod.mk c) ⁻¹' disagree (A × B) = Set.univ := by
      ext p; simp [disagree, e]
    rw [all, measure_univ]

private theorem row_measurable [DecidableEq A] : Measurable fun q : V × (A × A) ↦
    if q.2.1 = q.2.2 then
      (((stageKernel K D) (q.2.1, q.1)).prod ((stageKernel K D) (q.2.1, q.1))) (disagree B)
    else 1 := by
  classical
  refine Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd)
    ?_ measurable_const
  have h := (Kernel.measurable_coe (stageKernel K D ×ₖ stageKernel K D)
    (measurable_disagree B)).comp
      (measurable_snd.fst.prodMk (measurable_fst : Measurable (@Prod.fst V (A × A))))
  simpa only [Function.comp_def, Kernel.prod_apply] using h

/-- **First disagreement in an adaptive two-stage transcript.**
Draw two runs with independent samples and private randomness, sharing the seed of each stage.
Conditional on the first output pair, unequal labels already force different transcripts.
For equal labels $a$, the chance of a difference is the disagreement probability of the
second algorithm chosen at $a$, run with its own fresh sample blocks and shared seed.
Integrating these two cases gives the exact probability of unequal transcript pairs.

Source: Bun et al., [*Stability is Stable*, §1.4, item 3, p. 12](https://arxiv.org/pdf/2303.12921v2#page=12),
for adaptive composition. The exact first-disagreement identity in the Markov-kernel model is
derived here. Bun et al. combine two adaptively composed $\rho/2$-replicable stages into a
$\rho$-replicable algorithm (proof of Theorem 5.14, p. 65; §6.4.2, p. 81). -/
theorem adaptiveCompPair_disagreement (F : SeededSampleAlgorithm X U A m)
    (K : Kernel (A × (V × (Fin n → X))) B) [IsMarkovKernel K]
    (π : ProbabilityMeasure V) (D : ProbabilityMeasure X) [DecidableEq A] :
    ((adaptiveCompPair F K π).sharedSeedOutputLaw D : Measure ((A × B) × (A × B)))
        {p | p.1 ≠ p.2} =
      ∫⁻ p : A × A, (if p.1 = p.2 then
        ((secondStage K π p.1).sharedSeedOutputLaw D : Measure (B × B)) {q | q.1 ≠ q.2} else 1)
        ∂(F.sharedSeedOutputLaw D : Measure (A × A)) := by
  let J := stageKernel K D
  let row (v : V) (p : A × A) : ℝ≥0∞ :=
    if p.1 = p.2 then ((J (p.1, v)).prod (J (p.1, v))) (disagree B) else 1
  have hm : Measurable (Function.uncurry row) := row_measurable K D
  have avg (a : A) : ∫⁻ v, ((J (a, v)).prod (J (a, v))) (disagree B) ∂(π : Measure V) =
      ((secondStage K π a).sharedSeedOutputLaw D : Measure (B × B)) (disagree B) := by
    rw [sharedSeedOutputLaw_apply _ _ (measurable_disagree _)]
    simp only [J, stage_apply K π D]; rfl
  have havg (p : A × A) : ∫⁻ v, row v p ∂(π : Measure V) =
      (if p.1 = p.2 then ((secondStage K π p.1).sharedSeedOutputLaw D : Measure (B × B))
        (disagree B) else 1) := by
    by_cases h : p.1 = p.2 <;> simp [row, h, avg]
  rw [sharedSeedOutputLaw_apply _ _ (measurable_disagree _)]
  change (∫⁻ w : U × V, _ ∂(F.seedLaw : Measure U).prod (π : Measure V)) = _
  rw [lintegral_prod]
  · have pairLaw : (F.sharedSeedOutputLaw D : Measure (A × A)) =
        (F.outputLawGivenSeed D ×ₖ F.outputLawGivenSeed D) ∘ₘ (F.seedLaw : Measure U) := by
      ext s hs
      rw [sharedSeedOutputLaw_apply _ _ hs,
        Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
      simp only [Kernel.prod_apply]
    rw [pairLaw]
    change _ = ∫⁻ p : A × A, (if p.1 = p.2 then
      ((secondStage K π p.1).sharedSeedOutputLaw D : Measure (B × B)) (disagree B) else 1) ∂_
    simp_rw [← havg]
    rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable]
    · apply lintegral_congr; intro u
      rw [Kernel.prod_apply, ← lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr; intro v
      rw [conditional_pair F K π D u v, row_disagree]
      rfl
    · exact (hm.comp measurable_swap).lintegral_prod_right'.aemeasurable
  · simpa only [Kernel.prod_apply] using
      (Kernel.measurable_coe ((adaptiveCompPair F K π).outputLawGivenSeed D ×ₖ
        (adaptiveCompPair F K π).outputLawGivenSeed D) (measurable_disagree _)).aemeasurable

/-- **Pointwise replicability bounds add under adaptive two-stage composition.**
Suppose two runs disagree at the first stage with probability at most $r$, and that for every
common first output the fresh second-stage runs disagree with probability at most $s$, for
every input law in the specified family. The transcript pair then disagrees with probability
at most $r+s$. Both runs share each stage's seed but not its samples or private randomness.

Source: Bun et al., [*Stability is Stable*, §1.4, item 3, p. 12](https://arxiv.org/pdf/2303.12921v2#page=12),
for adaptive composition, and the proof of Theorem 5.14, p. 65, and §6.4.2, p. 81, where two
adaptively composed $\rho/2$-replicable stages give a $\rho$-replicable algorithm, for the sum
$r+s$. The proof here goes through the first-disagreement identity. -/
theorem isReplicable_adaptiveCompPair (𝒟 : Set (ProbabilityMeasure X)) {r s : ℝ≥0∞}
    (hF : F.IsReplicable 𝒟 r) (hK : ∀ a, (secondStage K π a).IsReplicable 𝒟 s) :
    (adaptiveCompPair F K π).IsReplicable 𝒟 (r + s) := by
  classical
  rw [isReplicable_iff] at hF ⊢
  intro D hD
  rw [adaptiveCompPair_disagreement]
  let μ : Measure (A × A) := F.sharedSeedOutputLaw D
  calc
    _ ≤ ∫⁻ p : A × A, (disagree A).indicator 1 p + s ∂μ := by
      apply lintegral_mono; intro p
      by_cases same : p.1 = p.2
      · simpa [disagree, same] using (isReplicable_iff ..).mp (hK p.1) D hD
      · simp [disagree, same]
    _ = μ (disagree A) + s := by
      rw [lintegral_add_left (measurable_one.indicator (measurable_disagree A)),
        lintegral_indicator_one (measurable_disagree A), lintegral_const]
      simp [μ]
    _ ≤ _ := add_le_add (hF D hD) le_rfl

end PairLaw

/-- **Adaptive composition of replicable algorithms.** Let stage `n`, for `n < k`, be a Markov
kernel `κ n` jointly measurable in the transcript of the earlier stages, its own seed, and its
own `m n`-sample block, with independent seed law `π n`, such that the pointwise algorithm
`secondStage (κ n) (π n) t` is `ρ n`-replicable over `𝒟` for every earlier transcript `t`.
Then the adaptive composite of the first `k` stages, on the sum of their sample sizes with the
product seed law, is `(∑ n < k, ρ n)`-replicable for the full transcript; for uniform `ρ` the
bound is `kρ`. The joint kernel is the measurable-choice formalization of "chosen in view of
the earlier outputs"; the `MeasurableEq` hypotheses are the standard measurability side
conditions (M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar
and J. Sorrell, *Stability is Stable*, STOC 2023, Section 1.4, item 3, via R. Impagliazzo,
R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*, STOC 2022, Lemma A.7 of
arXiv version 1). -/
theorem isReplicable_adaptiveComp
    {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type uY} [∀ n, MeasurableSpace (Y n)] [∀ n, MeasurableEq (Y n)]
    {Ω : ℕ → Type uΩ} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {κ : ∀ n, Kernel (transcript Y n × (Ω n × (Fin (m n) → X))) (Y n)}
    [∀ n, IsMarkovKernel (κ n)] {π : ∀ n, ProbabilityMeasure (Ω n)}
    (𝒟 : Set (ProbabilityMeasure X)) (ρ : ℕ → ℝ≥0∞) (k : ℕ)
    (h : ∀ n, n < k → ∀ t : transcript Y n,
      (secondStage (κ n) (π n) t).IsReplicable 𝒟 (ρ n)) :
    (adaptiveComp κ π k).IsReplicable 𝒟 (boundSum ρ k) := by
  induction k with
  | zero =>
    rw [isReplicable_iff]
    intro D _
    have eq : {p : transcript Y 0 × transcript Y 0 | p.1 ≠ p.2} = ∅ := by
      change {p : PUnit × PUnit | p.1 ≠ p.2} = ∅
      simp
    rw [eq, measure_empty]; exact le_rfl
  | succ k ih =>
    exact isReplicable_adaptiveCompPair (adaptiveComp κ π k) (κ k) (π k) 𝒟
      (ih (fun n hn ↦ h n (Nat.lt_succ_of_lt hn))) (h k (Nat.lt_succ_self k))

/-- **A uniform stage bound gives a linear adaptive transcript bound.**
For $k$ adaptive stages with independent fresh sample blocks and fresh stage seeds shared
between runs, suppose each stage at each possible earlier transcript has disagreement at most
$\rho$ on the given family of laws. Full-transcript disagreement is at most $k\rho$.

Source: Bun et al., [*Stability is Stable*, §1.4, item 3, p. 12](https://arxiv.org/pdf/2303.12921v2#page=12),
for the $O(k\rho)$ order bound. The additive bound with coefficient one is used in the proof of
Theorem 5.14, p. 65, and in §6.4.2, p. 81, of the same paper, and the hybrid argument in the
proof of Lemma A.7 of Impagliazzo et al.,
[*Reproducibility in Learning*, v1, p. 34](https://arxiv.org/pdf/2201.08430v1#page=35), bounds
each hybrid step by $\rho$. -/
theorem isReplicable_adaptiveComp_uniform
    {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type uY} [∀ n, MeasurableSpace (Y n)] [∀ n, MeasurableEq (Y n)]
    {Ω : ℕ → Type uΩ} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {κ : ∀ n, Kernel (transcript Y n × (Ω n × (Fin (m n) → X))) (Y n)}
    [∀ n, IsMarkovKernel (κ n)] {π : ∀ n, ProbabilityMeasure (Ω n)}
    (𝒟 : Set (ProbabilityMeasure X)) (ρ : ℝ≥0∞) (k : ℕ)
    (h : ∀ n, n < k → ∀ t : transcript Y n, (secondStage (κ n) (π n) t).IsReplicable 𝒟 ρ) :
    (adaptiveComp κ π k).IsReplicable 𝒟 (k * ρ) := by
  simpa [boundSum_eq_sum, nsmul_eq_mul] using isReplicable_adaptiveComp 𝒟 (fun _ ↦ ρ) k h

end Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm
