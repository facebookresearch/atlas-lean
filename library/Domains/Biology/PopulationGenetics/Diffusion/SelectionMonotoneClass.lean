/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.NeutralMonotoneClass
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Probability.Process.DyadicStoppingTime

/-!
# Monotone-class extensions of the Markov property of the Wright–Fisher diffusion with selection

`Diffusion.NeutralMonotoneClass` extends the strong Markov property of the neutral Wright–Fisher
diffusion from continuous one-time test functions to bounded measurable, multi-time and
whole-path functionals. This file does the same for the Wright–Fisher diffusion with genic
selection: a continuous `[0, 1]`-valued process `X` solving the selection martingale problem
`KimuraFixationProcess.IsWrightFisherSolution σ` (generator
`L_σ f = x (1 - x) / 2 · f'' + σ x (1 - x) · f'`) that is Markov, with respect to its filtration,
for a family of transition kernels `κ t` on `[0, 1]`.

The extensions are proved for an arbitrary family of Markov kernels `κ` satisfying the
Chapman–Kolmogorov equations; the Feller property (`x ↦ ∫ g dκ_t(x)` continuous for continuous
`g`) is used only at stopping times, through the dyadic approximation of the stopping time.

## Main results

* `IsKernelMarkovFamily`: a process `Y` adapted to a filtration and Markov for a kernel family
  `κ` on continuous test functions, in integrated form; its one-time, joint, multi-time and path
  laws (`map_restrict_eq_comp`, `map_restrict_finite_eq_comp`, `map_restrict_path_eq_comp`).
* `measurable_pathMeasure`, `pathKernel`: the canonical path measures of a Chapman–Kolmogorov
  family form a Markov kernel.
* `setIntegral_stoppedValue_add_eq_integral`: the strong Markov property for continuous `g`, for
  a Feller kernel family.
* `IsSelectionMarkov`: `X` solves the selection martingale problem and is Markov for `κ`.
* `IsSelectionMarkov.condExp_indicator_comp_stoppedValue_add`,
  `.condExp_indicator_finite_stoppedValue_add`, `.condExp_indicator_path_stoppedValue_add`: the
  strong Markov property for bounded measurable `g`, multi-time and whole-path functionals.
* `IsSelectionMarkov.condExp_path_add`: the simple Markov property at a deterministic time for
  whole-path functionals, with no Feller hypothesis.
* `isSelectionMarkov_zero_modifiedProcess`, `isFellerFamily_neutralKernel`: at `σ = 0` the
  hypotheses hold for the neutral realization with `neutralKernel`.

## Scope

The transition kernel of the selection diffusion is a hypothesis. Main has the selection
diffusion only as a solution of its martingale problem; neither well-posedness of that problem
for `σ ≠ 0` nor a selection semigroup or transition kernel (via Girsanov's theorem, or via the
Feller semigroup of `L_σ`) is formalized. The martingale-problem field identifies the process
and supplies path continuity and adaptedness; the Markov field, which ties `X` to `κ`, is what
the monotone-class arguments use. At `σ = 0` both are discharged for the neutral realization.
The only `σ ≠ 0` instance available is degenerate: the process frozen at the boundary state
`0`, with identity kernels (`MathlibExtTest`), where nothing ties `κ` to the selection dynamics
in the interior of `[0, 1]`.

## Method

As in `Diffusion.NeutralMonotoneClass`, with `neutralKernel` replaced by `κ`. On continuous test
functions the Markov property gives the kernel form of the one-step law on every event of the
past; finite measures on `[0, 1]` agreeing on continuous functions are equal. Joint laws follow
by uniqueness on rectangles, multi-time laws by induction on the number of times
(`MarkovSemigroupProjective.map_init_last_finiteChainLaw_snoc`), path laws by uniqueness on
measurable cylinders. At a stopping time `τ`, the one-step identity is proved by the dyadic
approximation `τₙ = ⌈2ⁿ τ⌉ / 2ⁿ` of `NeutralStrongMarkov`, using only continuity of `X` and of
`x ↦ ∫ g dκ_t(x)`.

## Source receipt

* Reused: `condExp_indicator_ae_eq_of_map_restrict`, `cylinder_eq_preimage`,
  `isStoppingTime_add_const`, `postFiltration` (`Diffusion.NeutralMonotoneClass`),
  `finiteChainKernel`, `map_init_last_finiteChainLaw_snoc`, `pathMeasure`,
  `map_ordered_pathMeasure` (`MathlibExt.Probability.MarkovSemigroupProjective`),
  `IsWrightFisherSolution` (`Diffusion.KimuraFixationProcess`),
  `isWrightFisherSolution_zero_modifiedProcess`, `condExp_modifiedProcess_eq_wfSemigroup`
  (`NeutralMartingaleProblem.Markov`), and the dyadic approximation of stopping times
  (`MathlibExt.Probability.Process.DyadicStoppingTime`).
* Copied and generalized from `neutralKernel` to a kernel family `κ`, about 370 lines:
  - from `Diffusion.NeutralMonotoneClass`, the public `rawMeasure_cylinder`,
    `measurable_rawMeasure`, `wfPathKernel` (here `pathMeasure_cylinder`,
    `measurable_pathMeasure`, `pathKernel`) and the public
    `IsNeutralMarkovFamily.map_restrict_eq_comp`, `.lintegral_step`,
    `.map_restrict_prod_eq_compProd`, `.map_restrict_finite_eq_comp`,
    `.map_restrict_path_eq_comp` (here on `IsKernelMarkovFamily`), copied because they are fixed
    to `neutralKernel`, together with their private helpers;
  - from `Diffusion.NeutralStrongMarkov`, the integrated identity at a dyadic approximation of a
    stopping time, with `wfSemigroup t g` replaced by an arbitrary continuous `P t g`.
  The post-`τ` Markov family and the three strong Markov theorems follow the proofs of
  `Diffusion.NeutralMonotoneClass` step for step. Re-deriving the neutral API as the
  `κ = neutralKernel` case of this file is a filed follow-up.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), ch. 4, §1 (Markov property for path functionals by monotone class), ch. 4, Thm. 2.7
  (Feller processes are strong Markov) and ch. 10 (Wright–Fisher diffusions with selection).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999),
  ch. III, §1 and §3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal unitInterval

namespace MathlibExt.Biology.PopulationGenetics.Diffusion.SelectionMonotoneClass

open MathlibExt.Probability.MarkovSemigroupProjective
open MathlibExt.Biology.PopulationGenetics.Diffusion.WrightFisherSemigroup
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralWrightFisherRaw
  (SamplePath neutralKernel neutralKernel_add rawMeasure modifiedProcess)
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem
  (naturalFiltration isWrightFisherSolution_zero_modifiedProcess
    condExp_modifiedProcess_eq_wfSemigroup)
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMonotoneClass
  (cylinder_eq_preimage condExp_indicator_ae_eq_of_map_restrict isStoppingTime_add_const
    postFiltration measurableSpace_le_postFiltration_zero)
open MathlibExt.Probability.DyadicStoppingTime

noncomputable section

/-- States are read in `[0, 1]` through `Set.projIcc`. -/
local notation "toI" => projIcc (0 : ℝ) 1 zero_le_one

/-- A family of kernels on `[0, 1]`, not assumed finite or Markov, is **Feller** if it maps
continuous functions to continuous functions: `x ↦ ∫ g dκ_t(x)` is continuous for every `t` and
every continuous `g`, the real integral being `0` when `g` is not `κ_t(x)`-integrable. -/
def IsFellerFamily (κ : ℝ≥0 → Kernel I I) : Prop :=
  ∀ (t : ℝ≥0) (g : C(I, ℝ)), Continuous fun x => ∫ y, g y ∂κ t x

variable {κ : ℝ≥0 → Kernel I I} [∀ t, IsMarkovKernel (κ t)]

/-! ### The path-measure kernel of a Chapman–Kolmogorov family -/

section PathKernel

variable (hκ : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)

/-- For Markov kernels `κ` satisfying the Chapman–Kolmogorov equations, the canonical path measure
of a measurable cylinder is given by the ordered finite-dimensional law. Here `x` is the input of
the construction: the time-`0` marginal of `pathMeasure κ hκ x` is `κ 0 x`, which is the point mass
at the input for every input exactly when `κ 0` is the identity kernel; that is not assumed. -/
theorem pathMeasure_cylinder (x : I) (J : Finset ℝ≥0) {S : Set (J → I)}
    (hS : MeasurableSet S) :
    pathMeasure κ hκ x (cylinder J S) =
      finiteChainKernel κ 0 (J.orderEmbOfFin rfl) x
        ((orderMeasurableEquiv J : (Fin J.card → I) ≃ᵐ (J → I)) ⁻¹' S) := by
  have hproj : Measurable fun ω : SamplePath => fun i => ω (J.orderEmbOfFin rfl i) :=
    Measurable.of_eval fun i => measurable_pi_apply (J.orderEmbOfFin rfl i)
  rw [cylinder_eq_preimage, ← Measure.map_apply hproj ((orderMeasurableEquiv J).measurable hS)]
  exact congrArg (fun ν : Measure (Fin J.card → I) => ν _) (map_ordered_pathMeasure κ hκ x J)

/-- **The path measure is measurable in the initial state.** For Markov kernels `κ` satisfying the
Chapman–Kolmogorov equations `hκ`, `x ↦ pathMeasure κ hκ x` is measurable. Here `x` is the input of
the construction: the time-`0` marginal of `pathMeasure κ hκ x` is `κ 0 x`, which is the point mass
at the input for every input exactly when `κ 0` is the identity kernel; that is not assumed. -/
theorem measurable_pathMeasure : Measurable fun x => pathMeasure κ hκ x := by
  refine Measurable.measure_of_isPiSystem generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by simp)
  intro C hC
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  simp_rw [pathMeasure_cylinder hκ _ J hS]
  exact Kernel.measurable_coe _ ((orderMeasurableEquiv J).measurable hS)

/-- The canonical path measures of a Chapman–Kolmogorov family of Markov kernels, as a Markov kernel
from the input state to sample paths. Here `x` is the input of the construction: the time-`0`
marginal of `pathMeasure κ hκ x` is `κ 0 x`, which is the point mass at the input for every input
exactly when `κ 0` is the identity kernel; that is not assumed. -/
def pathKernel : Kernel I SamplePath :=
  ⟨fun x => pathMeasure κ hκ x, measurable_pathMeasure hκ⟩

@[simp]
theorem pathKernel_apply (x : I) : pathKernel hκ x = pathMeasure κ hκ x :=
  rfl

instance isMarkovKernel_pathKernel : IsMarkovKernel (pathKernel hκ) :=
  ⟨fun x => by rw [pathKernel_apply]; infer_instance⟩

end PathKernel

/-! ### Integrals against a kernel pushed forward along a map -/

private theorem lintegral_comp_map {Ω : Type*} {mΩ : MeasurableSpace Ω} {β : Type*}
    [MeasurableSpace β] (K : Kernel I β) {ν : Measure Ω} {W : Ω → I} (hW : Measurable W)
    {F : β → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(K ∘ₘ ν.map W) = ∫⁻ ω, ∫⁻ y, F y ∂K (W ω) ∂ν := by
  rw [Measure.lintegral_bind K.aemeasurable hF.aemeasurable,
    lintegral_map hF.lintegral_kernel hW]

private theorem integral_comp_map {Ω : Type*} {mΩ : MeasurableSpace Ω} {β : Type*}
    [MeasurableSpace β] (K : Kernel I β) [IsMarkovKernel K] {ν : Measure Ω} [IsFiniteMeasure ν]
    {W : Ω → I} (hW : Measurable W) {F : β → ℝ} (hF : Measurable F) {C : ℝ}
    (hFC : ∀ y, ‖F y‖ ≤ C) :
    ∫ y, F y ∂(K ∘ₘ ν.map W) = ∫ ω, ∫ y, F y ∂K (W ω) ∂ν := by
  have hint : Integrable F ((K ∘ₖ Kernel.const Unit (ν.map W)) ()) :=
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hFC)
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint]
  simp only [Kernel.const_apply]
  exact integral_map hW.aemeasurable
    ((hF.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
      (κ := K)).aestronglyMeasurable

/-! ### Markov families for a kernel family -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- `Y` is a **Markov family for the kernel family `κ`** with respect to the filtration `𝒢` under
`μ`: each `Y u` is `𝒢 u`-measurable, and for `u ≤ v`, every `A ∈ 𝒢 u` and every continuous `g` on
`[0, 1]`, `∫_A g (Y v) dμ = ∫_A ∫ g dκ_{v - u}(Y u) dμ`. These are real integrals, `0` for a
non-integrable integrand; if the kernels are Markov and `μ` is finite they are genuine finite
integrals. Neither is assumed here, and the families after a deterministic or a stopping time do not
assume Markov kernels. -/
structure IsKernelMarkovFamily (κ : ℝ≥0 → Kernel I I) (μ : Measure Ω) (𝒢 : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → I) : Prop where
  measurable : ∀ u, Measurable[𝒢 u] (Y u)
  setIntegral_eq : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝒢 u] A → ∀ g : C(I, ℝ),
    ∫ ω in A, g (Y v ω) ∂μ = ∫ ω in A, ∫ y, g y ∂κ (v - u) (Y u ω) ∂μ

namespace IsKernelMarkovFamily

variable {𝒢 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → I}

omit [∀ t, IsMarkovKernel (κ t)] in
theorem measurable' (hY : IsKernelMarkovFamily κ μ 𝒢 Y) (u : ℝ≥0) : Measurable (Y u) :=
  (hY.measurable u).mono (𝒢.le u) le_rfl

/-- **Kernel form of the Markov property.** Let the `κ t` be Markov kernels, `μ` a finite measure
and `Y` a Markov family for `κ` with respect to `𝒢`: each `Y u` is `𝒢 u`-measurable and
`∫_A g (Y v) dμ = ∫_A ∫ g dκ_{v - u}(Y u) dμ` for `u ≤ v`, `A ∈ 𝒢 u` and continuous `g`. For `u ≤ v`
and `A ∈ 𝒢 u`, the image of `μ` restricted to `A` under `Y v` is its image under `Y u` pushed
through `κ (v - u)`. Images of `μ` restricted to `A` have total mass `μ A` and are not
normalized. -/
theorem map_restrict_eq_comp [IsFiniteMeasure μ] (hY : IsKernelMarkovFamily κ μ 𝒢 Y)
    {u v : ℝ≥0} (huv : u ≤ v) {A : Set Ω} (hA : MeasurableSet[𝒢 u] A) :
    (μ.restrict A).map (Y v) = κ (v - u) ∘ₘ (μ.restrict A).map (Y u) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (hY.measurable' v).aemeasurable f.continuous.aestronglyMeasurable,
    integral_comp_map _ (hY.measurable' u) f.continuous.measurable (C := ‖f‖)
      (f.norm_coe_le_norm ·)]
  exact hY.setIntegral_eq u v huv A hA f.toContinuousMap

/-- The kernel form of the Markov property for nonnegative measurable test functions. Let the `κ t`
be Markov kernels, `μ` a finite measure and `Y` a Markov family for `κ` with respect to `𝒢`: each
`Y u` is `𝒢 u`-measurable and `∫_A g (Y v) dμ = ∫_A ∫ g dκ_{v - u}(Y u) dμ` for `u ≤ v`, `A ∈ 𝒢 u`
and continuous `g`. Then for `u ≤ v`, every `A ∈ 𝒢 u` and every measurable `f : I → [0, ∞]`,
possibly unbounded, the lower integrals agree: `∫⁻_A f (Y v) dμ = ∫⁻_A ∫⁻ f dκ_{v - u}(Y u) dμ`. -/
theorem lintegral_step [IsFiniteMeasure μ] (hY : IsKernelMarkovFamily κ μ 𝒢 Y) {u v : ℝ≥0}
    (huv : u ≤ v) {A : Set Ω} (hA : MeasurableSet[𝒢 u] A) {f : I → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (Y v ω) ∂μ = ∫⁻ ω in A, ∫⁻ y, f y ∂κ (v - u) (Y u ω) ∂μ := by
  rw [← lintegral_map hf (hY.measurable' v), hY.map_restrict_eq_comp huv hA,
    lintegral_comp_map _ (hY.measurable' u) hf]

/-- **Joint law with the past.** Let the `κ t` be Markov kernels, `μ` a finite measure and `Y` a
Markov family for `κ` with respect to `𝒢`: each `Y u` is `𝒢 u`-measurable and
`∫_A g (Y v) dμ = ∫_A ∫ g dκ_{v - u}(Y u) dμ` for `u ≤ v`, `A ∈ 𝒢 u` and continuous `g`. For
`u ≤ v`, a `𝒢 u`-measurable `Z`, a measurable `φ` with `Y u = φ ∘ Z` and `A ∈ 𝒢 u`, the image of `μ`
restricted to `A` under `(Z, Y v)` is the image under `Z` composed with one kernel step from `φ`.
Images of `μ` restricted to `A` have total mass `μ A` and are not normalized. -/
theorem map_restrict_prod_eq_compProd [IsFiniteMeasure μ] (hY : IsKernelMarkovFamily κ μ 𝒢 Y)
    {β : Type*} [MeasurableSpace β] {u v : ℝ≥0} (huv : u ≤ v) {Z : Ω → β}
    (hZ : Measurable[𝒢 u] Z) {φ : β → I} (hφ : Measurable φ) (hZφ : ∀ ω, φ (Z ω) = Y u ω)
    {A : Set Ω} (hA : MeasurableSet[𝒢 u] A) :
    (μ.restrict A).map (fun ω => (Z ω, Y v ω)) =
      (μ.restrict A).map Z ⊗ₘ (κ (v - u)).comap φ hφ := by
  have hZ' : Measurable Z := hZ.mono (𝒢.le u) le_rfl
  have hA' : MeasurableSet A := 𝒢.le u _ hA
  have hrect : ∀ S, MeasurableSet S → ∀ B, MeasurableSet B →
      (μ.restrict A).map (fun ω => (Z ω, Y v ω)) (S ×ˢ B) =
        ((μ.restrict A).map Z ⊗ₘ (κ (v - u)).comap φ hφ) (S ×ˢ B) := by
    intro S hS B hB
    have hA₂ : MeasurableSet[𝒢 u] (Z ⁻¹' S ∩ A) := (hZ hS).inter hA
    have h := congrArg (fun ν : Measure I => ν B) (hY.map_restrict_eq_comp huv hA₂)
    rw [Measure.map_apply (hY.measurable' v) hB, Measure.bind_apply hB
      (Kernel.aemeasurable _), lintegral_map (Kernel.measurable_coe _ hB)
      (hY.measurable' u)] at h
    rw [Measure.map_apply (hZ'.prodMk (hY.measurable' v)) (hS.prod hB),
      Measure.compProd_apply_prod hS hB,
      setLIntegral_map hS (Kernel.measurable_coe _ hB) hZ', mk_preimage_prod,
      Measure.restrict_apply ((hZ' hS).inter (hY.measurable' v hB)),
      Measure.restrict_restrict (hZ' hS)]
    simp only [Kernel.comap_apply, hZφ]
    rw [← h, Measure.restrict_apply (hY.measurable' v hB)]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    tauto
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨S, hS, B, hB, rfl⟩
    exact hrect S hS B hB
  · rw [← univ_prod_univ]
    exact hrect _ MeasurableSet.univ _ MeasurableSet.univ

private theorem measurable_snoc {n : ℕ} :
    Measurable fun p : (Fin (n + 1) → I) × I => (Fin.snoc p.1 p.2 : Fin (n + 2) → I) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- The one-time chain law is one kernel step. This is the `n = 0` case of the private
`MarkovSemigroupProjective.lintegral_finiteChainLaw_cons`; delete it once that lemma is
public. -/
private theorem lintegral_finiteChainKernel_one (s : ℝ≥0) (t : Fin 1 → ℝ≥0) (x : I)
    {F : (Fin 1 → I) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂finiteChainKernel κ s t x = ∫⁻ y, F (fun _ => y) ∂κ (t 0 - s) x := by
  rw [finiteChainKernel, Kernel.map_apply _ (MeasurableEquiv.measurable _),
    lintegral_map hF (MeasurableEquiv.measurable _),
    Kernel.lintegral_compProd _ _ _
      (f := fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => I) 0).symm p))
      (hF.comp (MeasurableEquiv.measurable _))]
  refine lintegral_congr fun y => ?_
  rw [Kernel.prodMkLeft_apply, finiteChainKernel, Kernel.deterministic_apply,
    lintegral_dirac]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The multi-time law for at least one time, in integrated form. -/
private theorem lintegral_finite_succ [IsFiniteMeasure μ] (hY : IsKernelMarkovFamily κ μ 𝒢 Y) :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t → ∀ s, (∀ i, s ≤ t i) →
      ∀ A, MeasurableSet[𝒢 s] A → ∀ F : (Fin (n + 1) → I) → ℝ≥0∞, Measurable F →
        ∫⁻ ω in A, F (fun i => Y (t i) ω) ∂μ =
          ∫⁻ ω in A, ∫⁻ z, F z ∂finiteChainKernel κ s t (Y s ω) ∂μ
  | 0, t, _, s, hs, A, hA, F, hF => by
    have hfun : ∀ ω, (fun i => Y (t i) ω) = fun _ => Y (t 0) ω := fun ω => by
      funext i
      fin_cases i
      rfl
    simp_rw [hfun, lintegral_finiteChainKernel_one _ _ _ hF]
    exact hY.lintegral_step (hs 0) hA (hF.comp (Measurable.of_eval fun _ => measurable_id))
  | n + 1, t, ht, s, hs, A, hA, F, hF => by
    set τ : Fin (n + 1) → ℝ≥0 := Fin.init t with hτdef
    set b : ℝ≥0 := t (Fin.last (n + 1)) with hbdef
    set u : ℝ≥0 := τ (Fin.last n) with hudef
    have hτm : Monotone τ := ht.comp Fin.strictMono_castSucc.monotone
    have hub : u ≤ b := ht (Fin.le_last _)
    have hsu : s ≤ u := hs _
    have hZ : Measurable[𝒢 u] fun ω (i : Fin (n + 1)) => Y (τ i) ω := by
      let _ := 𝒢 u
      exact Measurable.of_eval fun i =>
        (hY.measurable (τ i)).mono (𝒢.mono (hτm (Fin.le_last i))) le_rfl
    have hZ' : Measurable fun ω (i : Fin (n + 1)) => Y (τ i) ω :=
      hZ.mono (𝒢.le u) le_rfl
    let G : (Fin (n + 1) → I) × I → ℝ≥0∞ := fun p => F (Fin.snoc p.1 p.2)
    have hG : Measurable G := hF.comp measurable_snoc
    let H : (Fin (n + 1) → I) → ℝ≥0∞ := fun w =>
      ∫⁻ y, G (w, y) ∂κ (b - u) (w (Fin.last n))
    have hH : Measurable H :=
      Measurable.lintegral_kernel_prod_right'
        (κ := (κ (b - u)).comap (fun w : Fin (n + 1) → I => w (Fin.last n))
          (measurable_pi_apply _)) hG
    have hsnoc : ∀ z : Fin (n + 2) → I, F z = G (Fin.init z, z (Fin.last (n + 1))) := fun z => by
      simp only [G, Fin.snoc_init_self]
    have hsplit : ∀ ω, F (fun i => Y (t i) ω) = G ((fun i => Y (τ i) ω), Y b ω) := fun ω => by
      rw [hsnoc]
      rfl
    have hchain : ∀ x, ∫⁻ z, F z ∂finiteChainKernel κ s t x =
        ∫⁻ w, H w ∂finiteChainKernel κ s τ x := fun x => by
      have ht' : t = Fin.snoc τ b := (Fin.snoc_init_self t).symm
      have hmap := map_init_last_finiteChainLaw_snoc κ x s τ b
      simp_rw [hsnoc]
      have hinit : Measurable fun z : Fin (n + 2) → I => (Fin.init z, z (Fin.last (n + 1))) :=
        (Measurable.of_eval fun i => measurable_pi_apply (Fin.castSucc i)).prodMk
          (measurable_pi_apply _)
      rw [ht', ← lintegral_map hG hinit]
      unfold finiteChainLaw at hmap
      rw [hmap, Measure.lintegral_compProd hG]
      rfl
    simp_rw [hsplit, hchain]
    rw [← lintegral_map hG (hZ'.prodMk (hY.measurable' b)),
      hY.map_restrict_prod_eq_compProd hub hZ (measurable_pi_apply (Fin.last n))
        (fun _ => rfl) (𝒢.mono hsu _ hA),
      Measure.lintegral_compProd hG]
    exact (lintegral_map hH hZ').trans
      (lintegral_finite_succ hY n τ hτm s (fun i => hs _) A hA H hH)

/-- **Multi-time law of a Markov family.** Let the `κ t` be Markov kernels, `μ` a finite measure and
`Y` a Markov family for `κ` with respect to `𝒢`: each `Y u` is `𝒢 u`-measurable and
`∫_A g (Y v) dμ = ∫_A ∫ g dκ_{v - u}(Y u) dμ` for `u ≤ v`, `A ∈ 𝒢 u` and continuous `g`. For times
`t₁ ≤ … ≤ tₙ` after `s` and `A ∈ 𝒢 s`, the image of `μ` restricted to `A` under `(Y t₁, …, Y tₙ)` is
its image under `Y s` pushed through the ordered finite-dimensional kernel
`finiteChainKernel κ s t`. Images of `μ` restricted to `A` have total mass `μ A` and are not
normalized. -/
theorem map_restrict_finite_eq_comp [IsFiniteMeasure μ] (hY : IsKernelMarkovFamily κ μ 𝒢 Y)
    {n : ℕ} {t : Fin n → ℝ≥0} (ht : Monotone t) {s : ℝ≥0} (hs : ∀ i, s ≤ t i) {A : Set Ω}
    (hA : MeasurableSet[𝒢 s] A) :
    (μ.restrict A).map (fun ω i => Y (t i) ω) =
      finiteChainKernel κ s t ∘ₘ (μ.restrict A).map (Y s) := by
  have hV : Measurable fun ω i => Y (t i) ω :=
    Measurable.of_eval fun i => hY.measurable' (t i)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hV, lintegral_comp_map _ (hY.measurable' s) hF]
  cases n with
  | zero =>
    refine lintegral_congr fun ω => ?_
    rw [finiteChainKernel, Kernel.deterministic_apply, lintegral_dirac' _ hF]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n => exact lintegral_finite_succ hY n t ht s hs A hA F hF

/-- **Path law of a Markov family.** Let the `κ t` be Markov kernels, `μ` a finite measure and `Y` a
Markov family for `κ` with respect to `𝒢`: each `Y u` is `𝒢 u`-measurable and
`∫_A g (Y v) dμ = ∫_A ∫ g dκ_{v - u}(Y u) dμ` for `u ≤ v`, `A ∈ 𝒢 u` and continuous `g`. If moreover
`κ` satisfies the Chapman–Kolmogorov equations `hκ`, then for `A ∈ 𝒢 0` the image of `μ` restricted
to `A` under the path `(Y u)_{u ≥ 0}` is its image under `Y 0` pushed through the path-measure
kernel `pathKernel hκ`. Images of `μ` restricted to `A` have total mass `μ A` and are not
normalized. The time-`0` marginal of `pathKernel hκ x` is `κ 0 x`. -/
theorem map_restrict_path_eq_comp [IsFiniteMeasure μ] (hκ : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hY : IsKernelMarkovFamily κ μ 𝒢 Y) {A : Set Ω} (hA : MeasurableSet[𝒢 0] A) :
    (μ.restrict A).map (fun ω u => Y u ω) = pathKernel hκ ∘ₘ (μ.restrict A).map (Y 0) := by
  have hpath : Measurable fun ω u => Y u ω := Measurable.of_eval hY.measurable'
  have hcyl : ∀ J : Finset ℝ≥0, ∀ S : Set (J → I), MeasurableSet S →
      (μ.restrict A).map (fun ω u => Y u ω) (cylinder J S) =
        (pathKernel hκ ∘ₘ (μ.restrict A).map (Y 0)) (cylinder J S) := by
    intro J S hS
    have hS' : MeasurableSet
        ((orderMeasurableEquiv J : (Fin J.card → I) ≃ᵐ (J → I)) ⁻¹' S) :=
      (orderMeasurableEquiv J).measurable hS
    have h := congrArg (fun ν : Measure (Fin J.card → I) =>
        ν ((orderMeasurableEquiv J : (Fin J.card → I) ≃ᵐ (J → I)) ⁻¹' S))
      (hY.map_restrict_finite_eq_comp (t := ⇑(J.orderEmbOfFin rfl)) (J.orderEmbOfFin rfl).monotone
        (fun _ => zero_le) hA)
    rw [Measure.map_apply (Measurable.of_eval fun i => hY.measurable' _) hS',
      Measure.bind_apply hS' (Kernel.aemeasurable _)] at h
    rw [Measure.map_apply hpath (hS.cylinder J),
      Measure.bind_apply (hS.cylinder J) (Kernel.aemeasurable _)]
    simp_rw [pathKernel_apply, pathMeasure_cylinder hκ _ J hS]
    rw [← h, cylinder_eq_preimage]
    rfl
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ ?_
  · intro C hC
    obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
    exact hcyl J S hS
  · have h := hcyl ∅ univ MeasurableSet.univ
    rwa [cylinder_univ] at h

end IsKernelMarkovFamily

/-! ### Dyadic approximation of a stopping time

Adapted from `Diffusion.NeutralStrongMarkov`, whose argument does not use any property of the
semigroup beyond continuity of `P_t g`. -/

variable {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- The integrated identity at a dyadic approximation of `τ`, for an arbitrary family of
operators `P` on continuous functions for which `X` is Markov. -/
private theorem setIntegral_dyadic [IsFiniteMeasure μ] {P : ℝ≥0 → C(I, ℝ) → C(I, ℝ)}
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (toI (X t ω)) | ℱ s] =ᵐ[μ] fun ω => P (t - s) g (toI (X s ω)))
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (t : ℝ≥0) (g : C(I, ℝ)) (n : ℕ) :
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (X (dyadicUp n (τ ω).untopA + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, P t g (toI (X (dyadicUp n (τ ω).untopA) ω)) ∂μ := by
  have hX := measurable_uncurry_of_continuous_of_stronglyAdapted hcont hadapt
  have hρ : Measurable fun ω => dyadicUp n (τ ω).untopA :=
    (measurable_dyadicUp n).comp hτ.measurable'.untopA
  have hS : ∀ k, MeasurableSet (A ∩ dyadicSet τ n k) := fun k =>
    ℱ.le _ _ (measurableSet_inter_dyadicSet hτ hA n k)
  have hU : A ∩ {ω | τ ω ≠ ⊤} = ⋃ k, A ∩ dyadicSet τ n k := by
    ext ω
    simp [dyadicSet]
  have hD : Pairwise (Function.onFun Disjoint fun k => A ∩ dyadicSet τ n k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, -, hi⟩ ⟨-, -, hj⟩
    exact hij (hi.symm.trans hj)
  rw [hU, integral_iUnion hS hD (integrable_comp_projIcc_time hX (hρ.add_const t) g).integrableOn,
    integral_iUnion hS hD (integrable_comp_projIcc_time hX hρ (P t g)).integrableOn]
  refine tsum_congr fun k => ?_
  have hm := hmarkov (grid n k) (grid n k + t) le_self_add g
  have hgap : grid n k + t - grid n k = t := add_tsub_cancel_left _ _
  calc ∫ ω in A ∩ dyadicSet τ n k, g (toI (X (dyadicUp n (τ ω).untopA + t) ω)) ∂μ
      = ∫ ω in A ∩ dyadicSet τ n k, g (toI (X (grid n k + t) ω)) ∂μ :=
        setIntegral_congr_fun (hS k) fun ω hω => by
          simp only [dyadicUp_of_mem_dyadicSet hω.2]
    _ = ∫ ω in A ∩ dyadicSet τ n k,
          (μ[fun ω => g (toI (X (grid n k + t) ω)) | ℱ (grid n k)]) ω ∂μ :=
        (setIntegral_condExp (ℱ.le _)
          (integrable_comp_projIcc ((hadapt _).mono (ℱ.le _)).measurable g)
          (measurableSet_inter_dyadicSet hτ hA n k)).symm
    _ = ∫ ω in A ∩ dyadicSet τ n k, P t g (toI (X (grid n k) ω)) ∂μ :=
        setIntegral_congr_ae (hS k) (hm.mono fun ω hω _ => by rw [hω, hgap])
    _ = ∫ ω in A ∩ dyadicSet τ n k, P t g (toI (X (dyadicUp n (τ ω).untopA) ω)) ∂μ :=
        (setIntegral_congr_fun (hS k) fun ω hω => by
          simp only [dyadicUp_of_mem_dyadicSet hω.2]).symm

/-- Let `μ` be a finite measure, `X` a process with continuous paths that is strongly adapted
to `ℱ`, `τ` an `ℱ`-stopping time, `B` an arbitrary set, `c ≥ 0` a shift and `h` a continuous
real-valued function on `[0, 1]`. Then, as `n → ∞`, the integral over `B` of
`h (toI (X (dyadicUp n (τ ω).untopA + c) ω))` tends to that of
`h (toI (X ((τ ω).untopA + c) ω))`; both times apply `untopA` to `τ ω` before adding `c`. -/
private theorem tendsto_setIntegral_dyadicUp [IsFiniteMeasure μ]
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ) (B : Set Ω) (c : ℝ≥0) (h : C(I, ℝ)) :
    Tendsto (fun n => ∫ ω in B, h (toI (X (dyadicUp n (τ ω).untopA + c) ω)) ∂μ) atTop
      (𝓝 (∫ ω in B, h (toI (X ((τ ω).untopA + c) ω)) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖h‖)
    (fun n => (measurable_comp_projIcc_time
      (measurable_uncurry_of_continuous_of_stronglyAdapted hcont hadapt)
      (((measurable_dyadicUp n).comp hτ.measurable'.untopA).add_const c) h).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => h.norm_coe_le_norm _)
    (Eventually.of_forall fun ω => ((h.continuous.comp continuous_projIcc).tendsto _).comp
      (((hcont ω).tendsto _).comp ((tendsto_dyadicUp _).add_const c)))

/-- The integrated strong Markov identity for an arbitrary operator family `P`. -/
private theorem setIntegral_stoppedValue_add_eq_op [IsFiniteMeasure μ]
    {P : ℝ≥0 → C(I, ℝ) → C(I, ℝ)}
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (toI (X t ω)) | ℱ s] =ᵐ[μ] fun ω => P (t - s) g (toI (X s ω)))
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) (g : C(I, ℝ)) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (stoppedValue X (fun ω => τ ω + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, P t g (toI (stoppedValue X τ ω)) ∂μ := by
  have hB : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter hτ.measurableSet_eq_top.compl
  have hcongr : ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (stoppedValue X (fun ω => τ ω + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (X ((τ ω).untopA + t) ω)) ∂μ :=
    setIntegral_congr_fun hB fun ω hω => by simp only [stoppedValue_add_of_ne_top hω.2]
  rw [hcongr]
  simp only [stoppedValue]
  have hL := tendsto_setIntegral_dyadicUp (μ := μ) hcont hadapt hτ (A ∩ {ω | τ ω ≠ ⊤}) t g
  have hR := tendsto_setIntegral_dyadicUp (μ := μ) hcont hadapt hτ (A ∩ {ω | τ ω ≠ ⊤}) 0 (P t g)
  simp only [add_zero] at hR
  exact tendsto_nhds_unique
    (hL.congr fun n => setIntegral_dyadic hcont hadapt hmarkov hτ hA t g n) hR

/-- The operator `g ↦ (x ↦ ∫ g dκ_t(x))` of a Feller family, on continuous functions. -/
private def kernelOp (hfeller : IsFellerFamily κ) (t : ℝ≥0) (g : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun x => ∫ y, g y ∂κ t x, hfeller t g⟩

/-! ### The strong Markov property for continuous test functions -/

omit [∀ t, IsMarkovKernel (κ t)] in
/-- **Strong Markov property for a Feller kernel family, integrated form.** Let `κ` be a Feller
family of kernels, `μ` a finite measure and `X` a real process with continuous paths, adapted to
`ℱ`, whose states are read in `[0, 1]` through the clamp `π = projIcc 0 1`, Markov for `κ`:
`μ[g (π (X t)) | ℱ s] = ∫ g dκ_{t - s}(π (X s))` almost surely for `s ≤ t` and every continuous `g`.
Then for every `ℱ`-stopping time `τ`, every `A ∈ ℱ_τ`, every `t ≥ 0` and every continuous `g`,
`∫_{A ∩ {τ < ∞}} g (π (X (τ + t))) dμ = ∫_{A ∩ {τ < ∞}} ∫ g dκ_t(π (X τ)) dμ`.

Source: Ethier & Kurtz (1986), ch. 4, Thm. 2.7; Revuz & Yor (1999), ch. III, §3. -/
theorem setIntegral_stoppedValue_add_eq_integral [IsFiniteMeasure μ]
    (hfeller : IsFellerFamily κ)
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (X t ω)) | ℱ s] =ᵐ[μ]
        fun ω => ∫ y, g y ∂κ (t - s) (projIcc (0 : ℝ) 1 zero_le_one (X s ω)))
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) (g : C(I, ℝ)) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
        g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X (fun ω => τ ω + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
        ∫ y, g y ∂κ t (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X τ ω)) ∂μ :=
  setIntegral_stoppedValue_add_eq_op (P := kernelOp hfeller) hcont hadapt hmarkov hτ t g hA

/-! ### The process after a stopping time -/

omit [∀ t, IsMarkovKernel (κ t)] in
/-- **The process after a stopping time is a Markov family.** Let `κ` be a Feller family of kernels,
`μ` a finite measure and `X` a real process with continuous paths, adapted to `ℱ`, whose states are
read in `[0, 1]` through the clamp `π = projIcc 0 1`, Markov for `κ`:
`μ[g (π (X t)) | ℱ s] = ∫ g dκ_{t - s}(π (X s))` almost surely for `s ≤ t` and every continuous `g`.
For an `ℱ`-stopping time `τ`, the clamped stopped values `u ↦ π (stoppedValue X (τ + u))`, equal to
`π (X (τ + u))` on `{τ < ∞}` and, on `{τ = ∞}`, to `π X` at the default finite time of the
stopped-value convention, form a Markov family for `κ` with respect to the filtration `ℱ_{τ + u}`
under `μ` restricted to `{τ < ∞}`. -/
theorem isKernelMarkovFamily_stoppedValue_add [IsFiniteMeasure μ]
    (hfeller : IsFellerFamily κ)
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (X t ω)) | ℱ s] =ᵐ[μ]
        fun ω => ∫ y, g y ∂κ (t - s) (projIcc (0 : ℝ) 1 zero_le_one (X s ω)))
    (hτ : IsStoppingTime ℱ τ) :
    IsKernelMarkovFamily κ (μ.restrict {ω | τ ω ≠ ⊤}) (postFiltration hτ)
      fun u ω => toI (stoppedValue X (fun ω => τ ω + u) ω) where
  measurable u := continuous_projIcc.measurable.comp
    (measurable_stoppedValue (hadapt.isStronglyProgressive_of_continuous hcont)
      (isStoppingTime_add_const hτ u))
  setIntegral_eq u v huv A hA g := by
    have hτu := isStoppingTime_add_const hτ u
    have hA' : MeasurableSet A := hτu.measurableSpace_le _ hA
    have hfin : {ω | τ ω + (u : WithTop ℝ≥0) ≠ ⊤} = {ω | τ ω ≠ ⊤} := by
      ext ω
      simp only [mem_ofPred_eq]
      induction τ ω with
      | top => simp only [WithTop.top_add]
      | coe r =>
        rw [← WithTop.coe_add]
        simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true]
    have hsum : (fun ω => τ ω + (u : WithTop ℝ≥0) + ((v - u : ℝ≥0) : WithTop ℝ≥0)) =
        fun ω => τ ω + v := by
      funext ω
      rw [add_assoc, ← WithTop.coe_add, add_tsub_cancel_of_le huv]
    have h := setIntegral_stoppedValue_add_eq_integral hfeller hcont hadapt hmarkov hτu
      (v - u) g hA
    simp only [hfin, hsum] at h
    rw [Measure.restrict_restrict hA']
    exact h

/-! ### The process after a deterministic time -/

/-- The σ-algebras `ℱ_{s + u}`, `u ≥ 0`, as a filtration. -/
def shiftFiltration (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq u := ℱ (s + u)
  mono' _ _ huv := ℱ.mono (add_le_add le_rfl huv)
  le' u := ℱ.le (s + u)

omit [∀ t, IsMarkovKernel (κ t)] in
/-- **The process after a deterministic time is a Markov family**, with no Feller hypothesis and no
path continuity: let `μ` be a finite measure and `X` a real process adapted to `ℱ`, whose states are
read in `[0, 1]` through the clamp `π = projIcc 0 1`, Markov for `κ`:
`μ[g (π (X t)) | ℱ s] = ∫ g dκ_{t - s}(π (X s))` almost surely for `s ≤ t` and every continuous `g`.
Then for every `s`, the states `π (X (s + u))` form a Markov family for `κ` with respect to the
filtration `ℱ_{s + u}`. -/
theorem isKernelMarkovFamily_shift (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (X t ω)) | ℱ s] =ᵐ[μ]
        fun ω => ∫ y, g y ∂κ (t - s) (projIcc (0 : ℝ) 1 zero_le_one (X s ω)))
    [IsFiniteMeasure μ] (s : ℝ≥0) :
    IsKernelMarkovFamily κ μ (shiftFiltration ℱ s) fun u ω => toI (X (s + u) ω) where
  measurable u := continuous_projIcc.measurable.comp (hadapt (s + u)).measurable
  setIntegral_eq u v huv A hA g := by
    have hA' : MeasurableSet[ℱ (s + u)] A := hA
    have hint : Integrable (fun ω => g (toI (X (s + v) ω))) μ :=
      integrable_comp_projIcc ((hadapt _).mono (ℱ.le _)).measurable g
    have hm := hmarkov (s + u) (s + v) (add_le_add le_rfl huv) g
    rw [add_tsub_add_eq_tsub_left] at hm
    change ∫ ω in A, g (toI (X (s + v) ω)) ∂μ =
      ∫ ω in A, ∫ y, g y ∂κ (v - u) (toI (X (s + u) ω)) ∂μ
    rw [← setIntegral_condExp (ℱ.le _) hint hA']
    exact setIntegral_congr_ae (ℱ.le _ _ hA') (hm.mono fun ω hω _ => hω)

/-! ### The Wright–Fisher diffusion with selection -/

/-- `X` is a **Wright–Fisher diffusion with scaled selection coefficient `sel` (`σ = 2Ns`), Markov
for the kernel family `κ`**: it solves the martingale problem `IsWrightFisherSolution sel` for the
generator `L_σ f = x (1 - x) / 2 * f'' + σ x (1 - x) * f'`, and for `s ≤ t` and every continuous
`g`, `μ[g (X t) | ℱ s] = ∫ g dκ_{t - s}(X s)` almost surely. Neither `μ` finite nor the kernels
Markov is required: the conditional expectation is `0` for a non-integrable input or a measure that
is not σ-finite on `ℱ s`, and the kernel integral is `0` for a non-integrable `g`. -/
structure IsSelectionMarkov (sel : ℝ) (κ : ℝ≥0 → Kernel I I) (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  solution : KimuraFixationProcess.IsWrightFisherSolution sel ℱ μ X
  markov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
    μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (X t ω)) | ℱ s] =ᵐ[μ]
      fun ω => ∫ y, g y ∂κ (t - s) (projIcc (0 : ℝ) 1 zero_le_one (X s ω))

namespace IsSelectionMarkov

variable {sel : ℝ}

omit [∀ t, IsMarkovKernel (κ t)] in
theorem continuous (hX : IsSelectionMarkov sel κ ℱ μ X) (ω : Ω) : Continuous fun t => X t ω :=
  hX.solution.2.1 ω

omit [∀ t, IsMarkovKernel (κ t)] in
theorem stronglyAdapted (hX : IsSelectionMarkov sel κ ℱ μ X) : StronglyAdapted ℱ X :=
  hX.solution.2.2.1

omit [∀ t, IsMarkovKernel (κ t)] in
private theorem measurable_stoppedValue_toI (hX : IsSelectionMarkov sel κ ℱ μ X)
    (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] fun ω => toI (stoppedValue X τ ω) :=
  continuous_projIcc.measurable.comp
    (measurable_stoppedValue (hX.stronglyAdapted.isStronglyProgressive_of_continuous
      hX.continuous) hτ)

private theorem stoppedValue_add_zero :
    (fun ω => toI (stoppedValue X (fun ω => τ ω + ((0 : ℝ≥0) : WithTop ℝ≥0)) ω)) =
      fun ω => toI (stoppedValue X τ ω) := by
  simp

/-- **Strong Markov property of the selection diffusion for bounded measurable `g`.** Let the `κ t`
be Markov kernels forming a Feller family, `μ` a finite measure and `X` a Wright–Fisher diffusion
with selection `sel`, Markov for `κ`: a continuous adapted solution with values in `[0, 1]` of the
selection martingale problem with `μ[g (X t) | ℱ s] = ∫ g dκ_{t - s}(X s)` almost surely for `s ≤ t`
and every continuous `g`. Then for every `ℱ`-stopping time `τ`, every `t ≥ 0` and every bounded
measurable `g` on `[0, 1]`, `μ[1_{τ < ∞} g (X (τ + t)) | ℱ_τ] = 1_{τ < ∞} ∫ g dκ_t(X τ)` almost
surely.

Source: Ethier & Kurtz (1986), ch. 4, §1 and Thm. 2.7; Revuz & Yor (1999), ch. III,
§1 and §3. -/
theorem condExp_indicator_comp_stoppedValue_add [IsFiniteMeasure μ]
    (hX : IsSelectionMarkov sel κ ℱ μ X) (hfeller : IsFellerFamily κ)
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) {g : I → ℝ} (hg : Measurable g) {C : ℝ}
    (hgC : ∀ y, ‖g y‖ ≤ C) :
    μ[{ω | τ ω ≠ ⊤}.indicator
        (fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X (fun ω => τ ω + t) ω))) |
        hτ.measurableSpace] =ᵐ[μ]
      {ω | τ ω ≠ ⊤}.indicator (fun ω =>
        ∫ y, g y ∂κ t (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X τ ω))) := by
  have hY := isKernelMarkovFamily_stoppedValue_add hfeller hX.continuous hX.stronglyAdapted
    hX.markov hτ
  have hle := measurableSpace_le_postFiltration_zero hτ
  have hS : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    hτ.measurable (measurableSet_singleton ⊤).compl
  refine condExp_indicator_ae_eq_of_map_restrict hτ.measurableSpace_le (hY.measurable' t)
    (hX.measurable_stoppedValue_toI hτ) hS (fun A hA => ?_) hg hgC
  have h := hY.map_restrict_eq_comp (u := 0) (v := t) zero_le (hle _ hA)
  rwa [tsub_zero, stoppedValue_add_zero] at h

/-- **Strong Markov property of the selection diffusion for multi-time functionals.** Let the `κ t`
be Markov kernels forming a Feller family, `μ` a finite measure and `X` a Wright–Fisher diffusion
with selection `sel`, Markov for `κ`: a continuous adapted solution with values in `[0, 1]` of the
selection martingale problem with `μ[g (X t) | ℱ s] = ∫ g dκ_{t - s}(X s)` almost surely for `s ≤ t`
and every continuous `g`. Then for every `ℱ`-stopping time `τ`, times `t₁ ≤ … ≤ tₙ` and every
bounded measurable `F` on `[0, 1]ⁿ`,
`μ[1_{τ < ∞} F (X (τ + t₁), …, X (τ + tₙ)) | ℱ_τ] = 1_{τ < ∞} ∫ F dP_t(X τ)` almost surely, where
`P_t = finiteChainKernel κ 0 t` is the ordered finite-dimensional law.

Source: Ethier & Kurtz (1986), ch. 4, §1 and Thm. 2.7; Revuz & Yor (1999), ch. III,
§1 and §3. -/
theorem condExp_indicator_finite_stoppedValue_add [IsFiniteMeasure μ]
    (hX : IsSelectionMarkov sel κ ℱ μ X) (hfeller : IsFellerFamily κ)
    (hτ : IsStoppingTime ℱ τ) {n : ℕ} {t : Fin n → ℝ≥0} (ht : Monotone t)
    {F : (Fin n → I) → ℝ} (hF : Measurable F) {C : ℝ} (hFC : ∀ y, ‖F y‖ ≤ C) :
    μ[{ω | τ ω ≠ ⊤}.indicator (fun ω =>
        F fun i => projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X (fun ω => τ ω + t i) ω)) |
        hτ.measurableSpace] =ᵐ[μ]
      {ω | τ ω ≠ ⊤}.indicator (fun ω => ∫ y, F y ∂finiteChainKernel κ 0 t
        (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X τ ω))) := by
  have hY := isKernelMarkovFamily_stoppedValue_add hfeller hX.continuous hX.stronglyAdapted
    hX.markov hτ
  have hle := measurableSpace_le_postFiltration_zero hτ
  have hS : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    hτ.measurable (measurableSet_singleton ⊤).compl
  refine condExp_indicator_ae_eq_of_map_restrict hτ.measurableSpace_le
    (Measurable.of_eval fun i => hY.measurable' (t i))
    (hX.measurable_stoppedValue_toI hτ) hS (fun A hA => ?_) hF hFC
  have h := hY.map_restrict_finite_eq_comp ht (fun _ => zero_le) (hle _ hA)
  rwa [stoppedValue_add_zero] at h

/-- **Strong Markov property of the selection diffusion for whole-path functionals.** Let the `κ t`
be Markov kernels forming a Feller family, `μ` a finite measure and `X` a Wright–Fisher diffusion
with selection `sel`, Markov for `κ`: a continuous adapted solution with values in `[0, 1]` of the
selection martingale problem with `μ[g (X t) | ℱ s] = ∫ g dκ_{t - s}(X s)` almost surely for `s ≤ t`
and every continuous `g`. If moreover `κ` satisfies the Chapman–Kolmogorov equations `hκ`, then for
every `ℱ`-stopping time `τ` and every bounded measurable `F` on sample paths `ℝ≥0 → [0, 1]` (product
σ-algebra), `μ[1_{τ < ∞} F ((X (τ + u))_{u ≥ 0}) | ℱ_τ] = 1_{τ < ∞} ∫ F d(pathMeasure κ hκ (X τ))`
almost surely. The path measure with input `y` has time-`0` marginal `κ 0 y`; this is the point
mass at the input for every input exactly when `κ 0` is the identity kernel, which is not assumed.

Source: Ethier & Kurtz (1986), ch. 4, §1 and Thm. 2.7; Revuz & Yor (1999), ch. III,
§1 and §3. -/
theorem condExp_indicator_path_stoppedValue_add [IsFiniteMeasure μ]
    (hX : IsSelectionMarkov sel κ ℱ μ X) (hfeller : IsFellerFamily κ)
    (hκ : ∀ s t, κ (s + t) = κ t ∘ₖ κ s) (hτ : IsStoppingTime ℱ τ) {F : SamplePath → ℝ}
    (hF : Measurable F) {C : ℝ} (hFC : ∀ y, ‖F y‖ ≤ C) :
    μ[{ω | τ ω ≠ ⊤}.indicator (fun ω =>
        F fun u => projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X (fun ω => τ ω + u) ω)) |
        hτ.measurableSpace] =ᵐ[μ]
      {ω | τ ω ≠ ⊤}.indicator (fun ω =>
        ∫ y, F y ∂pathMeasure κ hκ (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X τ ω))) := by
  have hY := isKernelMarkovFamily_stoppedValue_add hfeller hX.continuous hX.stronglyAdapted
    hX.markov hτ
  have hle := measurableSpace_le_postFiltration_zero hτ
  have hS : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    hτ.measurable (measurableSet_singleton ⊤).compl
  refine condExp_indicator_ae_eq_of_map_restrict (κ := pathKernel hκ) hτ.measurableSpace_le
    (Measurable.of_eval hY.measurable')
    (hX.measurable_stoppedValue_toI hτ) hS (fun A hA => ?_) hF hFC
  have h := hY.map_restrict_path_eq_comp hκ (hle _ hA)
  rwa [stoppedValue_add_zero] at h

/-- **Markov property of the selection diffusion for whole-path functionals at a deterministic
time**, with no Feller hypothesis. Let the `κ t` be Markov kernels satisfying the Chapman–Kolmogorov
equations `hκ`, `μ` a finite measure and `X` a continuous adapted `[0, 1]`-valued solution of the
selection martingale problem with `μ[g (X t) | ℱ s] = ∫ g dκ_{t - s}(X s)` almost surely for `s ≤ t`
and continuous `g`. Then for every `s ≥ 0` and every bounded measurable `F` on sample paths,
`μ[F ((X (s + u))_{u ≥ 0}) | ℱ_s] = ∫ F d(pathMeasure κ hκ (X s))` almost surely; the path measure
with input `y` has time-`0` marginal `κ 0 y`.

Source: Ethier & Kurtz (1986), ch. 4, §1; Revuz & Yor (1999), ch. III, §1. -/
theorem condExp_path_add [IsFiniteMeasure μ] (hX : IsSelectionMarkov sel κ ℱ μ X)
    (hκ : ∀ s t, κ (s + t) = κ t ∘ₖ κ s) (s : ℝ≥0) {F : SamplePath → ℝ} (hF : Measurable F)
    {C : ℝ} (hFC : ∀ y, ‖F y‖ ≤ C) :
    μ[fun ω => F fun u => projIcc (0 : ℝ) 1 zero_le_one (X (s + u) ω) | ℱ s] =ᵐ[μ]
      fun ω => ∫ y, F y ∂pathMeasure κ hκ (projIcc (0 : ℝ) 1 zero_le_one (X s ω)) := by
  have hY := isKernelMarkovFamily_shift hX.stronglyAdapted hX.markov s
  have hW : Measurable[ℱ s] fun ω => toI (X s ω) :=
    continuous_projIcc.measurable.comp (hX.stronglyAdapted s).measurable
  have hlaw : ∀ A, MeasurableSet[ℱ s] A →
      ((μ.restrict univ).restrict A).map (fun ω u => toI (X (s + u) ω)) =
        pathKernel hκ ∘ₘ ((μ.restrict univ).restrict A).map fun ω => toI (X s ω) := by
    intro A hA
    have hA' : MeasurableSet[shiftFiltration ℱ s 0] A := by
      change MeasurableSet[ℱ (s + 0)] A
      rwa [add_zero]
    have hmap := hY.map_restrict_path_eq_comp hκ hA'
    simp only [add_zero] at hmap
    simpa only [Measure.restrict_univ] using hmap
  have h := condExp_indicator_ae_eq_of_map_restrict (κ := pathKernel hκ) (ℱ.le s)
    (Measurable.of_eval hY.measurable') hW MeasurableSet.univ hlaw hF hFC
  simpa only [indicator_univ, pathKernel_apply] using h

end IsSelectionMarkov

/-! ### The neutral case -/

/-- The neutral Wright–Fisher transition kernels are Feller: `∫ g dK_t(x) = (P_t g)(x)`. -/
theorem isFellerFamily_neutralKernel : IsFellerFamily neutralKernel := fun t g => by
  have h : (fun x => ∫ y, g y ∂neutralKernel t x) = wfSemigroup (t : ℝ) g :=
    funext fun x => integral_wfTransitionKernel _ g x
  rw [h]
  exact (wfSemigroup (t : ℝ) g).continuous

/-- **At `σ = 0` the hypotheses hold.** The neutral realization `modifiedProcess x` under
`rawMeasure x` with its natural filtration is a Wright–Fisher diffusion with selection `0`,
Markov for `neutralKernel`. -/
theorem isSelectionMarkov_zero_modifiedProcess (x : I) :
    IsSelectionMarkov 0 neutralKernel (naturalFiltration x) (rawMeasure x)
      (modifiedProcess x) where
  solution := isWrightFisherSolution_zero_modifiedProcess x
  markov s t hst g := (condExp_modifiedProcess_eq_wfSemigroup x hst g).mono fun ω hω => by
    rw [hω, ← NNReal.coe_sub hst]
    exact (integral_wfTransitionKernel _ g _).symm

end

end MathlibExt.Biology.PopulationGenetics.Diffusion.SelectionMonotoneClass
