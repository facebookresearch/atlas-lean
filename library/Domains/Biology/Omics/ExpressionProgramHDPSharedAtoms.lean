/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ExpressionProgramHDP
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import MathlibExt.Probability.PoissonDirichlet

/-!
# Shared atoms in the expression program hierarchy

`IsExpressionProgramHDP.ae_sharedAtoms` shows that, for a standard Borel space of programs, the
corpus, all groups and all samples of the three-level hierarchy almost surely have the same atoms
and no other mass. Here an atom of a measure is a point of positive mass.

A Dirichlet process is concentrated on its atoms. If its base is concentrated on atoms too, the
process almost surely has exactly the atoms of the base: the stick-breaking weights are positive,
and independent draws from the base reach each of its atoms. In a standard Borel space it is a
measurable condition on two probability measures that they have the same atoms and no other mass,
so this passes from the conditional laws to the measures themselves, first for the groups and then
for the samples.

The hierarchical Dirichlet process is that of Teh, Jordan, Beal and Blei (2006), and the three-level
model of expression programs is that of Gerber et al. (2007). The Dirichlet process is Ferguson's
(1973), in Sethuraman's (1994) stick-breaking form. The result is formalized here, and the
formalization makes no claim of independence or priority.

## References

* T. S. Ferguson, *A Bayesian analysis of some nonparametric problems*, Ann. Statist. 1 (1973),
  209–230.
* [G. K. Gerber et al., *Automated discovery of functional generality of human gene expression
  programs*][gerber2007generality]
* J. Sethuraman, *A constructive definition of Dirichlet priors*, Statist. Sinica 4 (1994),
  639–650.
* Y. W. Teh, M. I. Jordan, M. J. Beal, D. M. Blei, *Hierarchical Dirichlet processes*, J. Amer.
  Statist. Assoc. 101 (2006), 1566–1581.
-/

open MeasureTheory ProbabilityTheory Set

namespace Domains.Biology.Omics

universe u

variable {Θ : Type*} [MeasurableSpace Θ]

/-! ### Measures with the same atoms -/

/-- The two measures have the same atoms and no other mass: each of them vanishes on the set of
points that are null for the other. -/
private def SameAtoms (μ ν : Measure Θ) : Prop :=
  μ {θ | ν {θ} = 0} = 0 ∧ ν {θ | μ {θ} = 0} = 0

private theorem SameAtoms.null_eq {μ ν : Measure Θ} (h : SameAtoms μ ν) :
    {θ | μ {θ} = 0} = {θ | ν {θ} = 0} :=
  Subset.antisymm (fun _ hθ ↦ measure_mono_null (singleton_subset_iff.2 hθ) h.2)
    fun _ hθ ↦ measure_mono_null (singleton_subset_iff.2 hθ) h.1

private theorem SameAtoms.symm {μ ν : Measure Θ} (h : SameAtoms μ ν) : SameAtoms ν μ :=
  And.symm h

private theorem SameAtoms.trans {μ ν ρ : Measure Θ} (h : SameAtoms μ ν) (h' : SameAtoms ν ρ) :
    SameAtoms μ ρ :=
  ⟨h'.null_eq ▸ h.1, h.null_eq ▸ h'.2⟩

/-- The identity kernel on measures, cut off to zero where the total mass exceeds one. -/
private noncomputable def cutoffKernel : Kernel (Measure Θ) Θ where
  toFun μ := if μ univ ≤ 1 then μ else 0
  measurable' := Measurable.ite
    (measurableSet_le (Measure.measurable_coe .univ) measurable_const) measurable_id
    measurable_const

private theorem cutoffKernel_apply {μ : Measure Θ} (h : μ univ ≤ 1) : cutoffKernel μ = μ :=
  ite_eq_left h

private instance isFiniteKernel_cutoffKernel : IsFiniteKernel (cutoffKernel (Θ := Θ)) :=
  ⟨1, ENNReal.one_lt_top, fun μ ↦ by
    by_cases h : μ univ ≤ 1
    · rwa [cutoffKernel_apply h]
    · simp [show cutoffKernel μ = 0 from ite_eq_right h]⟩

/-- The pairs of measures that have the same atoms and no other mass, together with all pairs in
which some total mass exceeds one. -/
private def sameAtomsSet (Θ : Type*) [MeasurableSpace Θ] : Set (Measure Θ × Measure Θ) :=
  {p | p.1 univ ≤ 1 → p.2 univ ≤ 1 → SameAtoms p.1 p.2}

private theorem measurableSet_sameAtomsSet [MeasurableEq Θ] : MeasurableSet (sameAtomsSet Θ) := by
  have hpoint : Measurable fun q : Measure Θ × Θ ↦ cutoffKernel q.1 {q.2} :=
    Kernel.measurable_kernel_prodMk_left (κ := cutoffKernel.comap Prod.fst measurable_fst)
      (t := {z : (Measure Θ × Θ) × Θ | z.2 = z.1.2})
      (measurableSet_eq_fun measurable_snd measurable_fst.snd)
  have hnull {f g : Measure Θ × Measure Θ → Measure Θ} (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {p | cutoffKernel (f p) {θ | cutoffKernel (g p) {θ} = 0} = 0} :=
    Kernel.measurable_kernel_prodMk_left (κ := cutoffKernel.comap f hf)
      (t := {z : (Measure Θ × Measure Θ) × Θ | cutoffKernel (g z.1) {z.2} = 0})
      (hpoint.comp ((hg.comp measurable_fst).prodMk measurable_snd) (measurableSet_singleton 0))
      (measurableSet_singleton 0)
  have hmass {f : Measure Θ × Measure Θ → Measure Θ} (hf : Measurable f) :
      MeasurableSet {p | f p univ ≤ 1} :=
    measurableSet_le ((Measure.measurable_coe .univ).comp hf) measurable_const
  convert (hmass measurable_fst).compl.union ((hmass measurable_snd).compl.union
    ((hnull measurable_fst measurable_snd).inter (hnull measurable_snd measurable_fst))) using 1
  ext p
  by_cases h1 : p.1 univ ≤ 1
  · by_cases h2 : p.2 univ ≤ 1
    · simp [sameAtomsSet, SameAtoms, h1, h2, cutoffKernel_apply]
    · simp [sameAtomsSet, h2]
  · simp [sameAtomsSet, h1]

/-! ### Atoms of a Dirichlet process -/

/-- A stick-breaking measure is concentrated on its atoms. -/
private theorem sameAtoms_stickBreakingMeasure [MeasurableSingletonClass Θ] (b : ℕ → ℝ)
    (x : ℕ → Θ) : SameAtoms (stickBreakingMeasure b x) (stickBreakingMeasure b x) := by
  set ν := stickBreakingMeasure b x with hν
  have hrange : ν (range x)ᶜ = 0 := by
    rw [hν, stickBreakingMeasure_apply _ _ (countable_range x).measurableSet.compl]
    simp
  have hnull : ν (⋃ θ ∈ range x ∩ {θ | ν {θ} = 0}, {θ}) = 0 :=
    (measure_biUnion_null_iff ((countable_range x).mono inter_subset_left)).2 fun _ hθ ↦ hθ.2
  have h : ν {θ | ν {θ} = 0} = 0 := by
    refine measure_mono_null (fun θ hθ ↦ ?_) (measure_union_null hrange hnull)
    by_cases hx : θ ∈ range x
    · exact Or.inr (mem_biUnion ⟨hx, hθ⟩ rfl)
    · exact Or.inl hx
  exact ⟨h, h⟩

/-- An atom of the base is almost surely an atom of the Dirichlet process. -/
private theorem ae_dirichletProcess_singleton_pos [MeasurableSingletonClass Θ] {α : ℝ}
    (hα : 0 < α) (H : Measure Θ) [IsProbabilityMeasure H] {θ : Θ} (hθ : 0 < H {θ}) :
    ∀ᵐ ν ∂dirichletProcess α hα H, 0 < ν {θ} := by
  have := isProbabilityMeasureBeta zero_lt_one hα
  have hweight : ∀ᵐ b ∂Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 α, ∀ k, 0 < stickWeight b k :=
    (ae_of_ae_map measurable_stickWeight_seq.aemeasurable (ae_gemMeasure_pos α hα)).mono
      fun _ h k ↦ (h k).1
  have hdraw : ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ H, ∃ k, x k = θ := by
    have hlt : H {θ}ᶜ < 1 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton θ)]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hθ.ne'
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      fun m ↦ ?_) bot_le
    calc Measure.infinitePi (fun _ : ℕ ↦ H) {x | ¬∃ k, x k = θ}
        ≤ Measure.infinitePi (fun _ : ℕ ↦ H) ((Finset.range m : Set ℕ).pi fun _ ↦ {θ}ᶜ) :=
          measure_mono fun x hx k _ hk ↦ hx ⟨k, hk⟩
      _ = H {θ}ᶜ ^ m := by
          rw [Measure.infinitePi_pi _ fun _ _ ↦ (measurableSet_singleton θ).compl]
          simp
  rw [dirichletProcess, ae_map_iff measurable_stickBreakingMeasure.aemeasurable
    (measurableSet_lt measurable_const (Measure.measurable_coe (measurableSet_singleton θ)))]
  filter_upwards [
    (measurePreserving_fst_sethuramanMeasure hα H).quasiMeasurePreserving.ae hweight,
    (measurePreserving_snd_sethuramanMeasure hα H).quasiMeasurePreserving.ae hdraw]
    with p hw ⟨k, hk⟩
  calc 0 < ENNReal.ofReal (stickWeight p.1 k) := ENNReal.ofReal_pos.2 (hw k)
    _ = (ENNReal.ofReal (stickWeight p.1 k) • Measure.dirac (p.2 k)) {θ} := by simp [hk]
    _ ≤ stickBreakingMeasure p.1 p.2 {θ} :=
      Measure.le_sum (fun k ↦ ENNReal.ofReal (stickWeight p.1 k) • Measure.dirac (p.2 k)) k {θ}

/-- If the base is concentrated on its atoms, then almost surely the Dirichlet process has the same
atoms and no other mass. -/
private theorem ae_sameAtoms_dirichletProcess [MeasurableSingletonClass Θ] {α : ℝ}
    (hα : 0 < α) {H : Measure Θ} [IsProbabilityMeasure H] (hH : SameAtoms H H) :
    ∀ᵐ ν ∂dirichletProcess α hα H, SameAtoms H ν := by
  have hcount : {θ | 0 < H {θ}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  have hmeas : MeasurableSet {θ | H {θ} = 0} := by
    convert hcount.measurableSet.compl using 1
    ext θ
    simp
  have hpos : ∀ᵐ ν ∂dirichletProcess α hα H, ∀ θ ∈ {θ | 0 < H {θ}}, 0 < ν {θ} :=
    (ae_ball_iff hcount).2 fun θ hθ ↦ ae_dirichletProcess_singleton_pos hα H hθ
  have hnull : ∀ᵐ ν ∂dirichletProcess α hα H, ν {θ | H {θ} = 0} = 0 := by
    have hmean := lintegral_dirichletProcess_apply α hα H hmeas
    rwa [hH.1, lintegral_eq_zero_iff (Measure.measurable_coe hmeas)] at hmean
  filter_upwards [hpos, hnull] with ν h1 h2
  refine ⟨measure_mono_null (fun θ hθ ↦ ?_) hH.1, h2⟩
  by_contra hne
  exact (h1 θ (pos_iff_ne_zero.2 hne)).ne' hθ

/-- **One level of the hierarchy.** Given the past, let the `Y i` be independent Dirichlet processes
whose bases have the atoms of `root` and no other mass. Then almost surely so do all the `Y i`. -/
private theorem ae_sameAtoms_of_hasCondDistrib [MeasurableEq Θ] {Ω A ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [Countable ι] {P : Measure Ω}
    {past : Ω → A} {Y : Ω → ι → Measure Θ} [∀ ω i, IsProbabilityMeasure (Y ω i)]
    {κ : Kernel A (ι → Measure Θ)} [IsSFiniteKernel κ] (hY : HasCondDistrib Y past κ P)
    {root : A → Measure Θ} (hroot : Measurable root) (hprob : ∀ ω, root (past ω) univ ≤ 1)
    {α : ℝ} (hα : 0 < α) {base : Ω → ι → Measure Θ} [∀ ω i, IsProbabilityMeasure (base ω i)]
    (hκ : ∀ᵐ ω ∂P, κ (past ω) = Measure.infinitePi fun i ↦ dirichletProcess α hα (base ω i))
    (hbase : ∀ᵐ ω ∂P, ∀ i, SameAtoms (root (past ω)) (base ω i)) :
    ∀ᵐ ω ∂P, ∀ i, SameAtoms (root (past ω)) (Y ω i) := by
  let E : Set (A × (ι → Measure Θ)) := {z | ∀ i, (root z.1, z.2 i) ∈ sameAtomsSet Θ}
  have hE : MeasurableSet E := by
    simp only [E, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_sameAtomsSet.preimage
      ((hroot.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hfibre : ∀ᵐ ω ∂P, ∀ᵐ y ∂κ (past ω), (past ω, y) ∈ E := by
    filter_upwards [hκ, hbase] with ω h1 h2
    rw [h1]
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [(measurePreserving_eval_infinitePi (fun i ↦ dirichletProcess α hα (base ω i))
      i).quasiMeasurePreserving.ae
        (ae_sameAtoms_dirichletProcess hα ((h2 i).symm.trans (h2 i)))] with y hy _ _
    exact (h2 i).trans hy
  have hjoint : ∀ᵐ z ∂P.map past ⊗ₘ κ, z ∈ E :=
    Measure.ae_compProd_of_ae_ae hE ((ae_map_iff hY.aemeasurable_fst
      (Kernel.measurable_kernel_prodMk_left hE.compl (measurableSet_singleton 0))).2 hfibre)
  filter_upwards [(HasLaw.ae_iff hY (measurableSet_setOfPred.1 hE)).2 hjoint] with ω hω i
  exact hω i (hprob ω) prob_le_one

/-! ### The expression program hierarchy -/

public section

/-- **Shared atoms of the three-level expression program model.** Suppose the program parameter
space is standard Borel. In the hierarchical model with positive concentrations, almost surely
there is one countable set of programs on which the corpus, every group and every sample
concentrate all their mass, and each of these measures assigns positive mass to each program
in the set. This allows a finite set of atoms, including when the program base is a point mass.

Source: [G. K. Gerber et al., *Automated discovery of functional generality of human gene
expression programs* (Results, Figure 3 and Protocol S1)][gerber2007generality]
(not read; unverified). -/
theorem IsExpressionProgramHDP.ae_sharedAtoms
    {Ω : Type*} {Θ L X : Type u} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [MeasurableSpace L] [MeasurableSpace X] {D : ℕ}
    {P : Measure Ω} {n : Fin D → ℕ} {γ α₀ α₁ δ : ℝ}
    {hγ : 0 < γ} {h₀ : 0 < α₀} {h₁ : 0 < α₁} {hδ : 0 < δ}
    {H : Measure Θ} [IsProbabilityMeasure H] {B : Measure L} [IsProbabilityMeasure B]
    {emit : Kernel Θ X} [IsMarkovKernel emit]
    {corpus : Ω → Measure Θ} [∀ ω, IsProbabilityMeasure (corpus ω)]
    {prior : Ω → Measure L} [∀ ω, IsProbabilityMeasure (prior ω)] {label : Ω → Fin D → L}
    {groups : Ω → ℕ → Measure Θ} [∀ ω g, IsProbabilityMeasure (groups ω g)]
    {samples : Ω → Fin D → Measure Θ} [∀ ω d, IsProbabilityMeasure (samples ω d)]
    {program : Ω → (Σ d, Fin (n d)) → Θ} {obs : Ω → (Σ d, Fin (n d)) → X}
    (h : IsExpressionProgramHDP P n γ α₀ α₁ δ hγ h₀ h₁ hδ H B emit corpus prior label
      groups samples program obs) :
    ∀ᵐ ω ∂P, ∃ S : Set Θ, S.Countable ∧
      (corpus ω Sᶜ = 0 ∧ ∀ θ ∈ S, 0 < corpus ω {θ}) ∧
      (∀ g, groups ω g Sᶜ = 0 ∧ ∀ θ ∈ S, 0 < groups ω g {θ}) ∧
      (∀ d, samples ω d Sᶜ = 0 ∧ ∀ θ ∈ S, 0 < samples ω d {θ}) := by
  obtain ⟨-, -, hroots, -, ⟨κ₀, hκ₀, hcond₀, heq₀⟩, ⟨κ₁, hκ₁, hcond₁, heq₁⟩, -, -⟩ := h
  have hcorpus : ∀ᵐ ω ∂P, SameAtoms (corpus ω) (corpus ω) := by
    have hlaw : ∀ᵐ μ ∂dirichletProcess γ hγ H, (μ, μ) ∈ sameAtomsSet Θ :=
      (ae_map_iff measurable_stickBreakingMeasure.aemeasurable
        (measurableSet_sameAtomsSet.preimage (measurable_id.prodMk measurable_id))).2
          (ae_of_all _ fun p _ _ ↦ sameAtoms_stickBreakingMeasure p.1 p.2)
    have hroot : ∀ᵐ r ∂P.map fun ω ↦ (corpus ω, prior ω), (r.1, r.1) ∈ sameAtomsSet Θ := by
      rw [hroots.map_eq]
      exact Measure.quasiMeasurePreserving_fst.ae hlaw
    filter_upwards [ae_of_ae_map hroots.aemeasurable hroot] with ω hω
    exact hω prob_le_one prob_le_one
  have hgroups : ∀ᵐ ω ∂P, ∀ g, SameAtoms (corpus ω) (groups ω g) :=
    ae_sameAtoms_of_hasCondDistrib hcond₀ (root := fun a ↦ a.1.1) (by fun_prop)
      (fun ω ↦ prob_le_one) h₀ heq₀ (hcorpus.mono fun ω h _ ↦ h)
  have hsamples : ∀ᵐ ω ∂P, ∀ d, SameAtoms (corpus ω) (samples ω d) :=
    ae_sameAtoms_of_hasCondDistrib hcond₁ (root := fun a ↦ a.1.1.1) (by fun_prop)
      (fun ω ↦ prob_le_one) h₁ heq₁ (hgroups.mono fun ω h d ↦ h _)
  filter_upwards [hcorpus, hgroups, hsamples] with ω hc hg hs
  have hcompl : {θ | 0 < corpus ω {θ}}ᶜ = {θ | corpus ω {θ} = 0} := by
    ext θ
    simp
  have key {ν : Measure Θ} (hν : SameAtoms (corpus ω) ν) :
      ν {θ | 0 < corpus ω {θ}}ᶜ = 0 ∧ ∀ θ ∈ {θ | 0 < corpus ω {θ}}, 0 < ν {θ} := by
    refine ⟨hcompl ▸ hν.2, fun θ hθ ↦ pos_iff_ne_zero.2 fun h0 ↦ ?_⟩
    exact (show 0 < corpus ω {θ} from hθ).ne' (hν.null_eq.ge h0)
  exact ⟨{θ | 0 < corpus ω {θ}}, Measure.countable_meas_level_set_pos measurable_id, key hc,
    fun g ↦ key (hg g), fun d ↦ key (hs d)⟩

end

end Domains.Biology.Omics
