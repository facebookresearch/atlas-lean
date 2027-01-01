/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Conditional measures on the fibres of a map

For a finite measure `P` on a nonempty standard Borel space `Ω` and a measurable map `π : Ω → T`,
the kernel `fiberKernel P π` disintegrates `P` over `π`. When equality on `T` is measurable
(`MeasurableEq T`), almost every conditional measure is carried by its fibre
(`ae_fiberKernel_fiber`). For measurable `π`, `π'`, a measure-preserving map intertwining them
through a measurable base map with a measurable left inverse transports the conditional laws at
almost every point (`ae_fiberKernel_map`). For measurable maps `π n`, each a measurable function of
the next, and measurable `B`, `c` times the measure of the event that some conditional probability
of `B` exceeds `c` is at most `P B` (`mul_measure_exists_lt_fiberKernel_le`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.FiberKernel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω T T' : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace T] [MeasurableSpace T']

/-- For a finite measure `P` on a nonempty standard Borel space and a measurable map `π`, the kernel
`fiberKernel P π` is a version of the conditional law of the point given `π`: Mathlib's
`condDistrib` of the identity. -/
noncomputable def fiberKernel (P : Measure Ω) [IsFiniteMeasure P] (π : Ω → T) : Kernel T Ω :=
  condDistrib id π P

/-- The conditional measures are probability measures. -/
instance instIsMarkovKernelFiberKernel (P : Measure Ω) [IsFiniteMeasure P] (π : Ω → T) :
    IsMarkovKernel (fiberKernel P π) := by
  unfold fiberKernel
  infer_instance

variable {P : Measure Ω} [IsFiniteMeasure P]

/-- Disintegration over a map: the measure of a set on the fibres over a measurable set. This is
`ProbabilityTheory.setLIntegral_condDistrib_of_measurableSet` for the identity map. -/
theorem setLIntegral_fiberKernel {π : Ω → T} (hπ : Measurable π) {A : Set Ω}
    (hA : MeasurableSet A) {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap π inferInstance] E) :
    ∫⁻ ω in E, fiberKernel P π (π ω) A ∂P = P (A ∩ E) := by
  rw [fiberKernel, setLIntegral_condDistrib_of_measurableSet hπ aemeasurable_id hA hE, preimage_id,
    inter_comm]

/-- Let `π` be measurable. When equality on `T` is measurable, almost every conditional measure is
carried by its fibre. -/
theorem ae_fiberKernel_fiber [MeasurableEq T] {π : Ω → T}
    (hπ : Measurable π) : ∀ᵐ ω ∂P, fiberKernel P π (π ω) {ω' | π ω' ≠ π ω} = 0 := by
  have h := compProd_map_condDistrib (μ := P) (X := π) (Y := id) hπ.aemeasurable aemeasurable_id
  have hD : MeasurableSet {p : T × Ω | π p.2 ≠ p.1} :=
    (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).compl
  have h0 : (P.map π ⊗ₘ fiberKernel P π) {p : T × Ω | π p.2 ≠ p.1} = 0 := by
    rw [fiberKernel, h, Measure.map_apply (hπ.prodMk measurable_id) hD]
    simp
  exact ae_of_ae_map hπ.aemeasurable (Measure.ae_ae_of_ae_compProd (ae_iff.2 (by simpa using h0)))
    |>.mono fun ω hω ↦ by simpa using ae_iff.1 hω

/-- Let `π` be measurable. If a measurable set `S` of pairs is null for the conditional measure over
every point, then `(π ω, ω)` lies in `S` for almost no `ω`. -/
theorem ae_notMem_of_fiberKernel {π : Ω → T} (hπ : Measurable π) {S : Set (T × Ω)}
    (hS : MeasurableSet S) (h : ∀ t, fiberKernel P π t (Prod.mk t ⁻¹' S) = 0) :
    ∀ᵐ ω ∂P, (π ω, ω) ∉ S := by
  have h1 := compProd_map_condDistrib (μ := P) (X := π) (Y := id) hπ.aemeasurable aemeasurable_id
  have h0 : (P.map π ⊗ₘ fiberKernel P π) S = 0 := by
    rw [Measure.compProd_apply hS]
    simp [h]
  rw [fiberKernel, h1, Measure.map_apply (hπ.prodMk measurable_id) hS] at h0
  exact measure_eq_zero_iff_ae_notMem.1 h0

/-- Let `π` and `π'` be measurable. If a measure-preserving map `a` sends the fibre of `π` over `t`
into that of `π'` over `b t`, where `b` is measurable with a measurable left inverse, then for
`P`-almost every `ω`, the pushforward by `a` of `fiberKernel P π (π ω)` equals
`fiberKernel P π' (π' (a ω))`. -/
theorem ae_fiberKernel_map {π : Ω → T} {π' : Ω → T'} (hπ : Measurable π) (hπ' : Measurable π')
    {a : Ω → Ω} (ha : MeasurePreserving a P P) {b : T → T'} {b' : T' → T} (hb : Measurable b)
    (hb' : Measurable b') (hbb' : ∀ t, b' (b t) = t) (hab : ∀ ω, π' (a ω) = b (π ω)) :
    ∀ᵐ ω ∂P, fiberKernel P π' (π' (a ω)) = (fiberKernel P π (π ω)).map a := by
  -- the kernel `t' ↦ a_* (fiberKernel P π (b' t'))` disintegrates `P` over `π'`
  set κ : Kernel T' Ω := ((fiberKernel P π).comap b' hb').map a with hκ
  have hκapply : ∀ t, κ t = (fiberKernel P π (b' t)).map a := fun t ↦ by
    rw [hκ, Kernel.map_apply _ ha.measurable, Kernel.comap_apply]
  have hκM : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ ha.measurable
  have hdis : P.map (fun ω ↦ (π' ω, id ω)) = P.map π' ⊗ₘ κ := by
    refine Measure.ext_prod fun {E' A} hE' hA ↦ ?_
    rw [Measure.compProd_apply_prod hE' hA, setLIntegral_map hE' (Kernel.measurable_coe _ hA) hπ',
      Measure.map_apply (hπ'.prodMk measurable_id) (hE'.prod hA)]
    have h1 : (fun ω ↦ (π' ω, id ω)) ⁻¹' (E' ×ˢ A) = A ∩ π' ⁻¹' E' := by
      ext ω
      simp [and_comm]
    have hAE : MeasurableSet (A ∩ π' ⁻¹' E') := hA.inter (hπ' hE')
    rw [h1, ← ha.measure_preimage hAE.nullMeasurableSet]
    have h2 : a ⁻¹' (A ∩ π' ⁻¹' E') = a ⁻¹' A ∩ π ⁻¹' (b ⁻¹' E') := by
      ext ω
      simp [hab]
    rw [h2, ← setLIntegral_fiberKernel (P := P) hπ (ha.measurable hA) ⟨_, hb hE', rfl⟩]
    have hF : Measurable fun ω ↦ κ (π' ω) A := (Kernel.measurable_coe _ hA).comp hπ'
    conv_rhs => rw [← ha.map_eq]
    rw [setLIntegral_map (hπ' hE') hF ha.measurable]
    have h3 : a ⁻¹' (π' ⁻¹' E') = π ⁻¹' (b ⁻¹' E') := by
      ext ω
      simp [hab]
    rw [h3]
    refine lintegral_congr fun ω ↦ ?_
    rw [hab, hκapply, hbb', Measure.map_apply ha.measurable hA]
  have h4 := condDistrib_ae_eq_of_measure_eq_compProd (μ := P) (X := π') (Y := id)
    hπ'.aemeasurable aemeasurable_id hdis
  have h5 := ha.quasiMeasurePreserving.ae (ae_of_ae_map hπ'.aemeasurable h4)
  filter_upwards [h5] with ω hω
  rw [fiberKernel, hω, hκapply, hab, hbb']

/-- Conditioning in two steps. Suppose `π' = q ∘ π`, `E = π ⁻¹' E'` and `π = Q ∘ π'` on `E`, with
all maps and `E'` measurable. For each measurable `A`, at `P`-almost every point of `E` the
conditional probability of `A ∩ E` given `π'` equals that of `E` given `π'` times that of `A` given
`π`. -/
theorem ae_fiberKernel_inter {π : Ω → T} {π' : Ω → T'} (hπ : Measurable π) (hπ' : Measurable π')
    {q : T → T'} (hq : Measurable q) (hqπ : ∀ ω, π' ω = q (π ω)) {E : Set Ω} {E' : Set T}
    (hE' : MeasurableSet E') (hE : E = π ⁻¹' E') {Q : T' → T} (hQ : Measurable Q)
    (hQE : ∀ ω ∈ E, π ω = Q (π' ω)) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, ω ∈ E → fiberKernel P π' (π' ω) (A ∩ E) =
      fiberKernel P π' (π' ω) E * fiberKernel P π (π ω) A := by
  have hEm : MeasurableSet E := hE ▸ hπ hE'
  -- the law of `π'` on `E` has density `fiberKernel P π' · E`
  have hdens : (P.restrict E).map π' = (P.map π').withDensity fun t ↦ fiberKernel P π' t E := by
    ext F hF
    rw [Measure.map_apply hπ' hF, Measure.restrict_apply (hπ' hF), withDensity_apply _ hF,
      setLIntegral_map hF (Kernel.measurable_coe _ hEm) hπ',
      setLIntegral_fiberKernel hπ' hEm ⟨F, hF, rfl⟩, inter_comm]
  have hg : Measurable fun t ↦ fiberKernel P π (Q t) A := (Kernel.measurable_coe _ hA).comp hQ
  have key : (fun t ↦ fiberKernel P π' t (A ∩ E)) =ᵐ[P.map π']
      fun t ↦ fiberKernel P π' t E * fiberKernel P π (Q t) A := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Kernel.measurable_coe _ (hA.inter hEm)) ((Kernel.measurable_coe _ hEm).mul hg)
      fun F hF _ ↦ ?_
    rw [setLIntegral_map hF (Kernel.measurable_coe _ (hA.inter hEm)) hπ',
      setLIntegral_fiberKernel hπ' (hA.inter hEm) ⟨F, hF, rfl⟩]
    have h1 : ∫⁻ t in F, fiberKernel P π' t E * fiberKernel P π (Q t) A ∂P.map π' =
        ∫⁻ t in F, fiberKernel P π (Q t) A ∂(P.restrict E).map π' := by
      rw [hdens, setLIntegral_withDensity_eq_setLIntegral_mul _ (Kernel.measurable_coe _ hEm) hg hF]
      rfl
    rw [h1, setLIntegral_map hF hg hπ', Measure.restrict_restrict (hπ' hF)]
    have h2 : ∫⁻ ω in π' ⁻¹' F ∩ E, fiberKernel P π (Q (π' ω)) A ∂P =
        ∫⁻ ω in π' ⁻¹' F ∩ E, fiberKernel P π (π ω) A ∂P :=
      setLIntegral_congr_fun ((hπ' hF).inter hEm) fun ω hω ↦ by simp only [hQE ω hω.2]
    have h3 : π' ⁻¹' F ∩ E = π ⁻¹' (q ⁻¹' F ∩ E') := by
      ext ω
      simp [hE, hqπ]
    rw [h2, h3, setLIntegral_fiberKernel hπ hA ⟨_, (hq hF).inter hE', rfl⟩, ← h3]
    congr 1
    ext ω
    simp only [mem_inter_iff]
    tauto
  filter_upwards [ae_of_ae_map hπ'.aemeasurable key] with ω hω hωE
  rw [hω, hQE ω hωE]

/-- **Maximal inequality for conditional measures.** For measurable maps `π n`, each a measurable
function of the next, and measurable `B`, `c` times the measure of the event that some conditional
probability of `B` exceeds `c` is at most `P B`. -/
theorem mul_measure_exists_lt_fiberKernel_le {π : ℕ → Ω → T} (hπ : ∀ n, Measurable (π n))
    (hmono : ∀ n, ∃ q : T → T, Measurable q ∧ ∀ ω, π n ω = q (π (n + 1) ω)) {B : Set Ω}
    (hB : MeasurableSet B) (c : ℝ≥0∞) :
    c * P {ω | ∃ n, c < fiberKernel P (π n) (π n ω) B} ≤ P B := by
  set 𝓕 : ℕ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (π n) inferInstance with h𝓕
  have h𝓕mono : Monotone 𝓕 := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    obtain ⟨q, hq, h⟩ := hmono n
    rintro _ ⟨E, hE, rfl⟩
    refine ⟨q ⁻¹' E, hq hE, ?_⟩
    ext ω
    simp [h]
  have h𝓕le : ∀ n, 𝓕 n ≤ (inferInstance : MeasurableSpace Ω) := fun n ↦ (hπ n).comap_le
  set S : ℕ → Set Ω := fun n ↦ {ω | c < fiberKernel P (π n) (π n ω) B} with hS
  have hSm : ∀ n, MeasurableSet[𝓕 n] (S n) := fun n ↦
    ⟨{t | c < fiberKernel P (π n) t B},
      measurableSet_lt measurable_const (Kernel.measurable_coe _ hB), rfl⟩
  have hdm : ∀ n, MeasurableSet[𝓕 n] (disjointed S n) := by
    intro n
    rw [disjointed_eq_inter_compl]
    refine @MeasurableSet.inter _ (𝓕 n) _ _ (hSm n) ?_
    refine @MeasurableSet.biInter _ _ (𝓕 n) _ _ (Set.to_countable _) fun m hm ↦ ?_
    exact @MeasurableSet.compl _ _ (𝓕 n) (h𝓕mono (le_of_lt hm) _ (hSm m))
  have hset : {ω | ∃ n, c < fiberKernel P (π n) (π n ω) B} = ⋃ n, disjointed S n := by
    rw [iUnion_disjointed]
    ext ω
    simp [hS]
  have hbound : ∀ n, c * P (disjointed S n) ≤ P (B ∩ disjointed S n) := by
    intro n
    rw [← setLIntegral_fiberKernel (hπ n) hB (hdm n), ← setLIntegral_const]
    refine setLIntegral_mono ((Kernel.measurable_coe _ hB).comp (hπ n)) fun ω hω ↦ ?_
    exact (disjointed_subset S n hω).le
  rw [hset, measure_iUnion (disjoint_disjointed S) fun n ↦ h𝓕le n _ (hdm n),
    ← ENNReal.tsum_mul_left]
  calc ∑' n, c * P (disjointed S n) ≤ ∑' n, P (B ∩ disjointed S n) := tsum_le_tsum hbound
    _ = P (⋃ n, B ∩ disjointed S n) := (measure_iUnion
        (fun m n hmn ↦ (disjoint_disjointed S hmn).mono inter_subset_right inter_subset_right)
        fun n ↦ hB.inter (h𝓕le n _ (hdm n))).symm
    _ ≤ P B := measure_mono (iUnion_subset fun n ↦ inter_subset_left)

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.FiberKernel
