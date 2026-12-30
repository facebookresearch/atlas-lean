/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Clipping
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Positivity

/-!
# Recovering spatial witnesses from cylinder limits

Test the cylinder limit against a spatial multiplier on each measurable time set. After
passing to this equality on almost every slice, use separability of the test pairs in two
copies of spatial `L²` to get one exceptional set independent of the spatial test.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal ContDiff

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3
local notation "Field3" => ℝ → X → ℝ
local notation "Idx" => Fin 3 → ℕ

variable {μ : Measure ℝ} {ν : Measure X} {w z : ℕ → Field3} {u v : Field3}

/-- For two measures on time and space, the fields and the limit are integrable on the
product, the limit is jointly measurable, and all pairings with essentially bounded tests
on the product converge. -/
public structure FieldLimit (μ : Measure ℝ) (ν : Measure X) (w : ℕ → Field3) (u : Field3) :
    Prop where
  measurable : Measurable (Function.uncurry u)
  terms : ∀ n, MemLp (Function.uncurry (w n)) 1 (μ.prod ν)
  limit : MemLp (Function.uncurry u) 1 (μ.prod ν)
  pair : ∀ ψ : ℝ × X → ℝ, MemLp ψ ⊤ (μ.prod ν) →
    Tendsto (fun n => ∫ y, w n y.1 y.2 * ψ y ∂μ.prod ν) atTop
      (𝓝 (∫ y, u y.1 y.2 * ψ y ∂μ.prod ν))

/-- Convergence against bounded tests persists along every strictly increasing subsequence. -/
public theorem FieldLimit.comp (h : FieldLimit μ ν w u) {ns : ℕ → ℕ} (hs : StrictMono ns) :
    FieldLimit μ ν (w ∘ ns) u :=
  ⟨h.measurable, fun j => h.terms (ns j), h.limit, fun ψ hψ => (h.pair ψ hψ).comp hs.tendsto_atTop⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem fixed_test_integral {s : Set ℝ} (hs : MeasurableSet s) {φ : X → ℝ}
    (hφ : MemLp φ ⊤ ν) (hu : MemLp (Function.uncurry u) 1 (μ.prod ν)) :
    (∫ t in s, ∫ x, u t x * φ x ∂ν ∂μ) =
      ∫ y, u y.1 y.2 * ((Prod.fst ⁻¹' s).indicator fun z : ℝ × X => φ z.2) y ∂μ.prod ν := by
  have hi := hu.integrable_mul ((hφ.comp_snd μ).indicator
    (hs.preimage measurable_fst).nullMeasurableSet)
  rw [← integral_indicator hs, integral_prod (fun y => u y.1 y.2 *
    ((Prod.fst ⁻¹' s).indicator fun z : ℝ × X => φ z.2) y) hi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ s <;> simp [ht]

/-- For finite time and space measures, convergence against bounded cylinder tests implies
convergence of the spatial pairing with any essentially bounded function, integrated over
any measurable time set. -/
public theorem FieldLimit.set_pair (h : FieldLimit μ ν w u) {s : Set ℝ} (hs : MeasurableSet s)
    {φ : X → ℝ} (hφ : MemLp φ ⊤ ν) :
    Tendsto (fun n => ∫ t in s, ∫ x, w n t x * φ x ∂ν ∂μ) atTop
      (𝓝 (∫ t in s, ∫ x, u t x * φ x ∂ν ∂μ)) := by
  rw [fixed_test_integral hs hφ h.limit]
  have he := h.pair _ ((hφ.comp_snd μ).indicator (hs.preimage measurable_fst).nullMeasurableSet)
  exact he.congr' (Eventually.of_forall fun n => (fixed_test_integral hs hφ (h.terms n)).symm)

private theorem pass_pair (h : FieldLimit μ ν w u) (h' : FieldLimit μ ν z v) (a : ℝ)
    {φ ψ : X → ℝ} (hφ : MemLp φ ⊤ ν) (hψ : MemLp ψ ⊤ ν)
    (he : ∀ n, ∀ᵐ t ∂μ, (∫ x, w n t x * φ x ∂ν) = a * ∫ x, z n t x * ψ x ∂ν) :
    ∀ᵐ t ∂μ, (∫ x, u t x * φ x ∂ν) = a * ∫ x, v t x * ψ x ∂ν := by
  have hf : Integrable (fun t => ∫ x, u t x * φ x ∂ν) μ :=
    (h.limit.integrable_mul (hφ.comp_snd μ)).integral_prod_left
  have hg : Integrable (fun t => ∫ x, v t x * ψ x ∂ν) μ :=
    (h'.limit.integrable_mul (hψ.comp_snd μ)).integral_prod_left
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf (hg.const_mul a)
  intro s hs _
  rw [integral_const_mul]
  refine tendsto_nhds_unique (h.set_pair hs hφ) (((h'.set_pair hs hψ).const_mul a).congr'
    (Eventually.of_forall fun n => ?_))
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_ae ((he n).mono fun _ ht => ht.symm))

omit [IsFiniteMeasure μ] in
private theorem simultaneous_pair {ι : Type} (a : ℝ) {φ ψ : ι → X → ℝ}
    (hu : ∀ᵐ t ∂μ, MemLp (u t) 2 ν) (hv : ∀ᵐ t ∂μ, MemLp (v t) 2 ν)
    (hφ : ∀ i, MemLp (φ i) 2 ν) (hψ : ∀ i, MemLp (ψ i) 2 ν)
    (he : ∀ i, ∀ᵐ t ∂μ, (∫ x, u t x * φ i x ∂ν) = a * ∫ x, v t x * ψ i x ∂ν) :
    ∀ᵐ t ∂μ, ∀ i, (∫ x, u t x * φ i x ∂ν) = a * ∫ x, v t x * ψ i x ∂ν := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let F := fun i => ((hφ i).toLp (φ i), (hψ i).toLp (ψ i))
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing ν 2 2
  have e {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
      P (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂ν := by
    unfold P
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  obtain ⟨s, hs, hsub, hd⟩ := exists_countable_dense_subset (range F)
  have hS : ∀ᵐ t ∂μ, ∀ y ∈ s, ∀ (ht : MemLp (u t) 2 ν) (ht' : MemLp (v t) 2 ν),
      P (ht.toLp (u t)) y.1 = a * P (ht'.toLp (v t)) y.2 := by
    refine (ae_ball_iff hs).mpr fun y hy => ?_
    obtain ⟨i, rfl⟩ := hsub hy
    filter_upwards [he i] with t ht h₁ h₂
    simpa only [F, e] using ht
  filter_upwards [hu, hv, hS] with t ht ht' h
  have hcl : IsClosed {y : Lp ℝ 2 ν × Lp ℝ 2 ν |
      P (ht.toLp (u t)) y.1 = a * P (ht'.toLp (v t)) y.2} :=
    isClosed_eq ((P _).continuous.comp continuous_fst)
      (continuous_const.mul ((P _).continuous.comp continuous_snd))
  intro i
  have H : P (ht.toLp (u t)) (F i).1 = a * P (ht'.toLp (v t)) (F i).2 :=
    closure_minimal (fun y hy => h y hy ht ht') hcl (hd (mem_range_self i))
  simpa only [F, e] using H

/-- For finite time measure and a bounded spatial domain with `C³` boundary, weak derivative
identities of any fixed order pass to two field limits whose slices lie in `L²` almost
everywhere. All compact interior tests are then valid on a common set of full time measure. -/
public theorem pass_derivative {Ω : Set X} (hΩ : IsBoundedC3Domain Ω) {m : Idx}
    (h : FieldLimit μ (volume.restrict Ω) w u) (h' : FieldLimit μ (volume.restrict Ω) z v)
    (hu : ∀ᵐ t ∂μ, MemLp (u t) 2 (volume.restrict Ω))
    (hv : ∀ᵐ t ∂μ, MemLp (v t) 2 (volume.restrict Ω))
    (he : ∀ n, ∀ᵐ t ∂μ, IsWeakDerivOn Ω m (w n t) (z n t)) :
    ∀ᵐ t ∂μ, IsWeakDerivOn Ω m (u t) (v t) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let I := {φ : X → ℝ // IsTestFunctionOn Ω φ}
  let φ := fun i : I => mixedDeriv m i.val
  have hφ (i : I) : MemLp (φ i) ⊤ (volume.restrict Ω) := by
    have ht : IsTestFunctionOn Ω (φ i) := by
      unfold φ mixedDeriv
      induction List.finRange 3 with
      | nil => exact i.property
      | cons j _ ih =>
        have hm : MapsTo (partialDeriv j) {f | IsTestFunctionOn Ω f} {f | IsTestFunctionOn Ω f} :=
          fun _ hf => CahnHilliardDarcySolute.isTestFunctionOn_partialDeriv hf j
        exact hm.iterate (m j) ih
    exact ht.1.continuous.memLp_of_hasCompactSupport ht.2.1
  have hψ (i : I) : MemLp i.val ⊤ (volume.restrict Ω) :=
    i.property.1.continuous.memLp_of_hasCompactSupport i.property.2.1
  have H := simultaneous_pair ((-1) ^ ∑ j, m j) (φ := φ) (ψ := fun i => i.val) hu hv
    (fun i => (hφ i).mono_exponent le_top) (fun i => (hψ i).mono_exponent le_top)
    (fun i => pass_pair h h' _ (hφ i) (hψ i) (fun n => (he n).mono fun _ hw =>
      hw.2.2 i.val i.property))
  filter_upwards [hu, hv, H] with t ht ht' hi
  exact ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (ht.locallyIntegrable (by norm_num)),
    locallyIntegrableOn_of_locallyIntegrable_restrict (ht'.locallyIntegrable (by norm_num)),
    fun p hp => hi ⟨p, hp⟩⟩

/-! ### One extraction for the function and its derivative witnesses -/

variable {Ω : Set X} {T : ℝ} {k : ℕ} {q C : ℝ≥0∞}
  {D : ℕ → Idx → Field3} {G : Idx → Field3}

local notation "τ" => volume.restrict (Ioo 0 T)
local notation "σ" => volume.restrict Ω

omit [IsFiniteMeasure μ] in
private theorem slice_measurable (h : AEStronglyMeasurable (Function.uncurry u) (μ.prod ν)) :
    AEStronglyMeasurable (fun t => eLpNorm (u t) 2 ν) μ := by
  let g := h.mk (Function.uncurry u)
  have hm : Measurable (Function.uncurry (Function.curry g)) := h.stronglyMeasurable_mk.measurable
  refine (measurable_slice_norm ν hm).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h.ae_eq_mk] with t ht
  exact (eLpNorm_congr_ae ht).symm

private theorem index_iff (m : Idx) : m ∈ multiIndices 3 k ↔ ∑ i, m i ≤ k := by
  rw [multiIndices, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_iff_right_of_imp fun h i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
  exact (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

/-- On a bounded three-dimensional domain with `C³` boundary, every derivative through
order `k` of an `L^q(H^k)` field, and the field itself, satisfy the same mixed-norm bound
as the sum of the witness norms. -/
public theorem component_bound (hΩ : IsBoundedC3Domain Ω)
    (h : IsBochnerSobolev k 2 q Ω T u G) :
    eLpNorm (fun t => eLpNorm (u t) 2 σ) q τ ≤ bochnerSobolevNorm k 2 q Ω T G ∧
    ∀ m : Idx, ∑ i, m i ≤ k →
      eLpNorm (fun t => eLpNorm (G m t) 2 σ) q τ ≤ bochnerSobolevNorm k 2 q Ω T G := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have hb (m : Idx) (hm : ∑ i, m i ≤ k) :
      eLpNorm (fun t => eLpNorm (G m t) 2 σ) q τ ≤ bochnerSobolevNorm k 2 q Ω T G := by
    have ha := h.2.1 m hm
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at ha
    refine eLpNorm_mono_eNorm_ae (slice_measurable ha) (Eventually.of_forall fun t => ?_)
    exact Finset.single_le_sum (f := fun j => eLpNorm (G j t) 2 σ)
      (fun _ _ => zero_le) ((index_iff m).mpr hm)
  refine ⟨le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (hb 0 (by simp)), hb⟩
  filter_upwards [h.2.2.1] with t ht
  exact (eLpNorm_congr_ae (witness_zero hΩ.2.2.1 ht)).symm

omit [IsFiniteMeasure ν] in
private theorem slices_finite (hq : 1 ≤ q) (h : MemLp (fun t => eLpNorm (u t) 2 ν) q μ) :
    ∀ᵐ t ∂μ, MemLp (u t) 2 ν := by
  have h₁ := h.mono_exponent hq
  apply ae_lt_top' h.aemeasurable
  simpa only [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable, eNorm_eq_self]
    using h₁.eLpNorm_ne_top

private theorem extract_family {ι : Type} (s : Finset ι) (F : ι → ℕ → Field3)
    (hq : 1 < q) (h₂ : q ≤ 2) (hC : C ≠ ⊤)
    (hm : ∀ i ∈ s, ∀ n, AEStronglyMeasurable (Function.uncurry (F i n)) (μ.prod ν))
    (hb : ∀ i ∈ s, ∀ n, eLpNorm (fun t => eLpNorm (F i n t) 2 ν) q μ ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ι → Field3, ∀ i ∈ s,
      FieldLimit μ ν (F i ∘ ns) (g i) ∧ ∀ r A : ℝ≥0∞, 1 ≤ r →
        (∀ n, eLpNorm (fun t => eLpNorm (F i n t) 2 ν) r μ ≤ A) →
        eLpNorm (fun t => eLpNorm (g i t) 2 ν) r μ ≤ A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ns, hns, g, hg⟩ := ih
      (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hi' := Finset.mem_insert_self i s
    obtain ⟨ms, hms, v, hv, hvi, hv₀, hpair, hlim⟩ := extract_mixed
      (w := fun n => Function.uncurry (F i (ns n))) (fun n => hm i hi' (ns n))
      hq h₂ hC (fun n => hb i hi' (ns n))
    refine ⟨ns ∘ ms, hns.comp hms, Function.update g i (Function.curry v), fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨⟨hv, fun n => hvi (ms n), hv₀, hpair⟩, fun r A hr h =>
        hlim r A hr (fun n => h (ns (ms n)))⟩
    · rw [Function.update_of_ne hji]
      have h := hg j ((Finset.mem_insert.mp hj).resolve_left hji)
      exact ⟨h.1.comp hms, h.2⟩

private theorem assemble_slices (hΩ : IsBoundedC3Domain Ω) (hq : 1 ≤ q) (hC : C ≠ ⊤)
    (h : ∀ n, IsBochnerSobolev k 2 q Ω T (w n) (D n))
    (hw : FieldLimit τ σ w u) (hu : eLpNorm (fun t => eLpNorm (u t) 2 σ) q τ ≤ C)
    (hd : ∀ m : Idx, ∑ i, m i ≤ k → FieldLimit τ σ (fun n => D n m) (G m) ∧
      eLpNorm (fun t => eLpNorm (G m t) 2 σ) q τ ≤ C) :
    IsBochnerSobolev k 2 q Ω T u G := by
  have hb (m : Idx) (hm : ∑ i, m i ≤ k) : MemLp (fun t => eLpNorm (G m t) 2 σ) q τ :=
    (hd m hm).2.trans_lt (lt_top_iff_ne_top.mpr hC)
  have hu' := slices_finite (u := u) hq (μ := τ) (ν := σ)
    (hu.trans_lt (lt_top_iff_ne_top.mpr hC))
  refine ⟨hw.measurable.aestronglyMeasurable,
    fun m hm => (hd m hm).1.measurable.aestronglyMeasurable, ?_, ?_⟩
  · have H (m : Idx) (hm : ∑ i, m i ≤ k) : ∀ᵐ t ∂τ,
        MemLp (G m t) 2 σ ∧ IsWeakDerivOn Ω m (u t) (G m t) := by
      have ht := slices_finite (u := G m) hq (hb m hm)
      exact ht.and (pass_derivative hΩ hw (hd m hm).1 hu' ht
        (fun n => (h n).2.2.1.mono fun _ hh => (hh.2 m hm).2))
    have Hall := ae_all_iff.mpr fun m => ae_all_iff.mpr (H m)
    exact hu'.and Hall
  · exact memLp_finsetSum (multiIndices 3 k) (fun m hm => hb m ((index_iff m).mp hm))

/-- On a bounded three-dimensional domain with `C³` boundary, assume the given Sobolev
witness families are uniformly bounded in `L^q(H^k)`, `1 < q ≤ 2`. A single subsequence
converges against all bounded cylinder tests for the field and every derivative of order
at most `k`. Their limits form an `L^q(H^k)` witness family. Every additional uniform
`L^r(H^l)` estimate with `1 ≤ r ≤ ∞` and `l ≤ k` gives membership in that space for the
same limit family. -/
public theorem extract_witnesses (hΩ : IsBoundedC3Domain Ω) (hq : 1 < q) (h₂ : q ≤ 2)
    (h : ∀ n, IsBochnerSobolev k 2 q Ω T (w n) (D n)) (hC : C ≠ ⊤)
    (hb : ∀ n, bochnerSobolevNorm k 2 q Ω T (D n) ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (u : Field3) (G : Idx → Field3),
      FieldLimit τ σ (w ∘ ns) u ∧
      (∀ m : Idx, ∑ i, m i ≤ k → FieldLimit τ σ (fun j => D (ns j) m) (G m)) ∧
      IsBochnerSobolev k 2 q Ω T u G ∧
      ∀ l ≤ k, ∀ r A : ℝ≥0∞, 1 ≤ r → A ≠ ⊤ →
        (∀ n, IsBochnerSobolev l 2 r Ω T (w n) (D n)) →
        (∀ n, bochnerSobolevNorm l 2 r Ω T (D n) ≤ A) → IsBochnerSobolev l 2 r Ω T u G := by
  classical
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let s := insert (none : Option Idx) ((multiIndices 3 k).image some)
  let F := fun i : Option Idx => i.elim w (fun m n => D n m)
  have hs (m : Idx) : some m ∈ s ↔ ∑ i, m i ≤ k := by simp [s, index_iff]
  have hn : none ∈ s := Finset.mem_insert_self ..
  have hm (i) (hi : i ∈ s) (n) :
      AEStronglyMeasurable (Function.uncurry (F i n)) (Measure.prod τ σ) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    cases i with
    | none => exact (h n).1
    | some m => exact (h n).2.1 m ((hs m).mp hi)
  have hbound (i) (hi : i ∈ s) (n) : eLpNorm (fun t => eLpNorm (F i n t) 2 σ) q τ ≤ C := by
    obtain ⟨h₁, h₂⟩ := component_bound hΩ (h n)
    cases i with
    | none => exact h₁.trans (hb n)
    | some m => exact (h₂ m ((hs m).mp hi)).trans (hb n)
  obtain ⟨ns, hns, g, hg⟩ := extract_family s F hq h₂ hC hm hbound
  let G := fun m => g (some m)
  have ha (l : ℕ) (hl : l ≤ k) (r A : ℝ≥0∞) (hr : 1 ≤ r) (hA : A ≠ ⊤)
      (hsob : ∀ n, IsBochnerSobolev l 2 r Ω T (w n) (D n))
      (hb' : ∀ n, bochnerSobolevNorm l 2 r Ω T (D n) ≤ A) :
      IsBochnerSobolev l 2 r Ω T (g none) G := by
    refine assemble_slices (w := w ∘ ns) (D := D ∘ ns) hΩ hr hA (fun j => hsob (ns j))
      (hg none hn).1 ((hg none hn).2 _ _ hr (fun n =>
        (component_bound hΩ (hsob n)).1.trans (hb' n))) (fun m hm => ?_)
    have hm' := hg (some m) ((hs m).mpr (hm.trans hl))
    exact ⟨hm'.1, hm'.2 _ _ hr (fun n =>
      ((component_bound hΩ (hsob n)).2 m hm).trans (hb' n))⟩
  exact ⟨ns, hns, g none, G, (hg none hn).1, fun m hm => (hg _ ((hs m).mpr hm)).1,
    ha k le_rfl q C hq.le hC h hb, ha⟩

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
