/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.DirichletProcessMoments
public import MathlibExt.Probability.Distributions.Dirichlet
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Finite-dimensional marginals of the Dirichlet process

Sethuraman's stick-breaking law has the Dirichlet marginals of Ferguson's definition.
The Blackwell–MacQueen predictive rule on a partition and Dirichlet–multinomial
conjugacy give the same recurrence for mixed moments. The laws are concentrated on
the unit cube, where the coordinate polynomials determine a finite measure.

* T. S. Ferguson, *A Bayesian analysis of some nonparametric problems*, Ann. Statist. 1
  (1973), no. 2, 209–230, DOI 10.1214/aos/1176342360, §3.
* J. Sethuraman, *A constructive definition of Dirichlet priors*, Statist. Sinica 4
  (1994), no. 2, 639–650, Theorem 3.4.
-/

open MeasureTheory Finset
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

private def cellCount {ι : Type*} [DecidableEq ι] {n : ℕ} (w : Fin n → ι) (i : ι) : ℕ :=
  (univ.filter fun j ↦ w j = i).card

private theorem sum_cellCount {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (w : Fin n → ι) :
    ∑ i, cellCount w i = n := by
  simp [cellCount, sum_card_fiberwise_eq_card_filter]

private theorem blackwellMacQueen_partition_succ {ι : Type*} [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) (H : Measure X) [IsProbabilityMeasure H]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Function.onFun Disjoint A))
    {n : ℕ} (w : Fin (n + 1) → ι) :
    blackwellMacQueen α H (n + 1) (Set.univ.pi (A ∘ w)) =
      blackwellMacQueen α H n (Set.univ.pi (A ∘ w ∘ Fin.castSucc)) *
        ENNReal.ofReal ((α * H.real (A (w (Fin.last n))) +
          cellCount (w ∘ Fin.castSucc) (w (Fin.last n))) / (α + n)) := by
  classical
  rw [blackwellMacQueen_succ_pi α H (A ∘ w) (fun i ↦ hA (w i)), mul_comm, ← setLIntegral_const]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi (fun i ↦ hA (w i.castSucc))) ?_
  intro xs hxs
  rw [Set.mem_univ_pi] at hxs
  let i := w (Fin.last n)
  change polyaUrnPredictive α H xs (A i) =
    ENNReal.ofReal ((α * H.real (A i) + cellCount (w ∘ Fin.castSucc) i) / (α + n))
  have hcount : (univ.filter fun j ↦ xs j ∈ A i).card = cellCount (w ∘ Fin.castSucc) i := by
    unfold cellCount
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    constructor
    · intro hj
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hxs j) hj
    · intro hj
      exact hj ▸ hxs j
  rw [polyaUrnPredictive_apply α H xs (hA i), hcount,
    show H (A i) = ENNReal.ofReal (H.real (A i)) from
      (ENNReal.ofReal_toReal (measure_ne_top H (A i))).symm,
    ← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (mul_nonneg hα.le measureReal_nonneg) (Nat.cast_nonneg _),
    ← ENNReal.ofReal_div_of_pos (by positivity)]

private theorem lintegral_dirichletMeasure_word_succ {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) {n : ℕ} (w : Fin (n + 1) → Fin (m + 1)) :
    (∫⁻ x, ∏ j, ENNReal.ofReal (x (w j)) ∂dirichletMeasure a) =
      (∫⁻ x, ∏ j : Fin n, ENNReal.ofReal (x (w j.castSucc)) ∂dirichletMeasure a) *
        ENNReal.ofReal ((a (w (Fin.last n)) + cellCount (w ∘ Fin.castSucc) (w (Fin.last n))) /
          ((∑ i, a i) + n)) := by
  let i := w (Fin.last n)
  let k := cellCount (w ∘ Fin.castSucc)
  let b := fun j ↦ a j + (k j : ℝ)
  have hb (j) : 0 < b j := add_pos_of_pos_of_nonneg (ha j) (Nat.cast_nonneg _)
  have hsum : ∑ j, b j = (∑ j, a j) + n := by
    rw [show b = (fun j ↦ a j + (k j : ℝ)) from rfl, sum_add_distrib, ← Nat.cast_sum]
    rw [sum_cellCount]
  have hprod (x : Fin (m + 1) → ℝ) :
      (∏ j : Fin n, ENNReal.ofReal (x (w j.castSucc))) = ∏ j, ENNReal.ofReal (x j) ^ k j := by
    simpa only [Function.comp_apply, Finset.prod_const, k, cellCount] using
      (Finset.prod_fiberwise' univ (w ∘ Fin.castSucc) (fun j ↦ ENNReal.ofReal (x j))).symm
  have := isProbabilityMeasure_dirichletMeasure hb
  have hd := withDensity_prod_pow_dirichletMeasure ha k
  have hm := congrArg (fun μ : Measure (Fin (m + 1) → ℝ) ↦ μ Set.univ) hd
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    smul_eq_mul, measure_univ, mul_one] at hm
  have hi : Measurable fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (x i) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply i)
  simp_rw [Fin.prod_univ_castSucc, hprod]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (x i) ∂(dirichletMeasure a).withDensity
        (fun x ↦ ∏ j, ENNReal.ofReal (x j) ^ k j) :=
      (lintegral_withDensity_eq_lintegral_mul _ (measurable_prod_ofReal_pow k) hi).symm
    _ = _ := by
      rw [hd, lintegral_smul_measure, smul_eq_mul, lintegral_dirichletMeasure_apply hb, hsum, ← hm]

private noncomputable def continuousMapIntegral {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ] :
    C(K, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ integral_add
        ((ContinuousMap.equivBoundedOfCompact K ℝ f).integrable μ)
        ((ContinuousMap.equivBoundedOfCompact K ℝ g).integrable μ)
      map_smul' := fun r f ↦ integral_smul r (⇑f) }
    (μ.real Set.univ) fun f ↦
      (ContinuousMap.equivBoundedOfCompact K ℝ f).norm_integral_le_mul_norm μ

-- Work on the cube itself, so there is no integrability issue for a polynomial.
private theorem eq_of_unitCube_moments {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 1) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 1)
    (hm : ∀ {n : ℕ} (w : Fin n → ι),
      ∫⁻ x, ∏ j, ENNReal.ofReal (x (w j)) ∂μ = ∫⁻ x, ∏ j, ENNReal.ofReal (x (w j)) ∂ν) :
    μ = ν := by
  let _ := Fintype.ofFinite ι
  let K := Set.Icc (0 : ι → ℝ) 1
  have hcompact : IsCompact K := isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  have hK : MeasurableSet K := isClosed_Icc.measurableSet
  let e : K → (ι → ℝ) := Subtype.val
  have he : Measurable e := measurable_subtype_coe
  let p := μ.comap e
  let q := ν.comap e
  have hp : p.map e = μ := (map_comap_subtype_coe hK μ).trans
    (Measure.restrict_eq_self_of_ae_mem hμ)
  have hq : q.map e = ν := (map_comap_subtype_coe hK ν).trans
    (Measure.restrict_eq_self_of_ae_mem hν)
  have : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).1
    (by rw [hp]; infer_instance)
  have : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).1
    (by rw [hq]; infer_instance)
  let c (i : ι) : C(K, ℝ) := ⟨fun x ↦ x.val i, (continuous_apply i).comp continuous_subtype_val⟩
  let S := Algebra.adjoin ℝ (Set.range c)
  have hsep : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ y.val i :=
      not_forall.mp (fun h ↦ hxy (Subtype.ext (funext h)))
    exact ⟨c i, ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  let L := continuousMapIntegral p - continuousMapIntegral q
  have hspan : S.toSubmodule ≤ LinearMap.ker L.toLinearMap := by
    apply (Algebra.adjoin_toSubmodule_le ℝ).2
    intro f hf
    have hword : ∃ (n : ℕ) (w : Fin n → ι), f = ∏ j, c (w j) := by
      induction hf using Submonoid.closure_induction_left with
      | one => exact ⟨0, Fin.elim0, by simp⟩
      | mul_left g hg f _ ih =>
        obtain ⟨i, rfl⟩ := hg
        obtain ⟨n, w, rfl⟩ := ih
        exact ⟨n + 1, Fin.snoc w i, by simp [Fin.prod_univ_castSucc, mul_comm]⟩
    obtain ⟨n, w, rfl⟩ := hword
    have hmeas : Measurable (fun x : ι → ℝ ↦ ∏ j, ENNReal.ofReal (x (w j))) :=
      Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply (w j))
    have hprod (x : K) : 0 ≤ (∏ j, c (w j)) x := by
      rw [ContinuousMap.prod_apply]
      exact Finset.prod_nonneg fun j _ ↦ x.property.1 (w j)
    have hprod' (x : K) : ENNReal.ofReal ((∏ j, c (w j)) x) =
        ∏ j, ENNReal.ofReal (e x (w j)) := by
      rw [ContinuousMap.prod_apply]
      exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ x.property.1 (w j)
    have hw := hm w
    rw [← hp, ← hq, lintegral_map hmeas he, lintegral_map hmeas he] at hw
    have hs (ρ : Measure K) : AEStronglyMeasurable (⇑(∏ j, c (w j))) ρ :=
      (∏ j, c (w j)).continuous.measurable.aestronglyMeasurable
    change (∫ x, (∏ j, c (w j)) x ∂p) - (∫ x, (∏ j, c (w j)) x ∂q) = 0
    rw [sub_eq_zero, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hprod) (hs p),
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hprod) (hs q)]
    simp_rw [hprod']
    exact congrArg ENNReal.toReal hw
  have hL (f : C(K, ℝ)) : L f = 0 :=
    closure_minimal (fun g hg ↦ hspan hg) (isClosed_eq L.continuous continuous_const)
      (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints S hsep f)
  have hpq : p = q := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
    sub_eq_zero.mp (hL f.toContinuousMap)
  rw [← hp, ← hq, hpq]

public section

/-- **Finite-dimensional marginals of the Dirichlet process** (Ferguson 1973, §3; Sethuraman
1994, Theorem 3.4): on a measurable partition `A₀, …, A_m` of `X` with `H(Aᵢ) > 0`, the vector
`(G(A₀), …, G(A_m))` has the Dirichlet law `Dir(α H(A₀), …, α H(A_m))`. -/
theorem map_dirichletProcess_partition (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {m : ℕ} (A : Fin (m + 1) → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hcover : ⋃ i, A i = Set.univ)
    (hpos : ∀ i, 0 < H (A i)) :
    (dirichletProcess α hα H).map (fun ν i ↦ (ν (A i)).toReal) =
      dirichletMeasure fun i ↦ α * H.real (A i) := by
  let D := dirichletProcess α hα H
  let f (ν : Measure X) (i : Fin (m + 1)) := (ν (A i)).toReal
  let a (i : Fin (m + 1)) := α * H.real (A i)
  have hf : Measurable f := measurable_pi_iff.2 fun i ↦
    ENNReal.measurable_toReal.comp (Measure.measurable_coe (hA i))
  have ha (i) : 0 < a i := mul_pos hα (ENNReal.toReal_pos (hpos i).ne' (measure_ne_top H _))
  have hsum : ∑ i, a i = α := by
    rw [show a = (fun i ↦ α * H.real (A i)) from rfl, ← mul_sum,
      ← measureReal_iUnion_fintype hdisj hA, hcover, probReal_univ, mul_one]
  have : IsProbabilityMeasure (D.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2
    inferInstance
  have := isProbabilityMeasure_dirichletMeasure ha
  have hD : ∀ᵐ ν ∂D, ν Set.univ = 1 := by
    rw [show D = (sethuramanMeasure α hα H).map (fun p ↦ stickBreakingMeasure p.1 p.2) from rfl,
      ae_map_iff measurable_stickBreakingMeasure.aemeasurable
        (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const)]
    filter_upwards [(StickBreakingProcess.isDirichlet_sethuraman α hα H).ae_isProbabilityMeasure_G]
      with p hp
    exact hp.measure_univ
  have hle (ν : Measure X) (hν : ν Set.univ = 1) (i : Fin (m + 1)) : ν (A i) ≤ 1 :=
    hν ▸ measure_mono (Set.subset_univ _)
  have hμ : ∀ᵐ x ∂D.map f, x ∈ Set.Icc 0 1 := by
    refine (ae_map_iff (p := (· ∈ Set.Icc 0 1)) hf.aemeasurable isClosed_Icc.measurableSet).2 ?_
    filter_upwards [hD] with ν hν
    exact ⟨fun _ ↦ ENNReal.toReal_nonneg, fun i ↦ by
      change (ν (A i)).toReal ≤ (1 : ℝ)
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hle ν hν i)⟩
  have hν : ∀ᵐ x ∂dirichletMeasure a, x ∈ Set.Icc 0 1 := by
    filter_upwards [ae_dirichletMeasure a] with x hx
    refine ⟨fun i ↦ (hx.1 i).le, fun i ↦ ?_⟩
    change x i ≤ (1 : ℝ)
    rw [← hx.2]
    exact Finset.single_le_sum (fun j _ ↦ (hx.1 j).le) (mem_univ i)
  change D.map f = dirichletMeasure a
  apply eq_of_unitCube_moments hμ hν
  have hmoment {n : ℕ} (w : Fin n → Fin (m + 1)) :
      (∫⁻ x, ∏ j, ENNReal.ofReal (x (w j)) ∂D.map f) =
        blackwellMacQueen α H n (Set.univ.pi (A ∘ w)) := by
    have hm : Measurable (fun x : Fin (m + 1) → ℝ ↦ ∏ j, ENNReal.ofReal (x (w j))) :=
      Finset.measurable_prod _ fun j _ ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply (w j))
    rw [lintegral_map hm hf]
    rw [← lintegral_dirichletProcess_prod α hα H (A ∘ w) (fun j ↦ hA (w j))]
    apply lintegral_congr_ae
    filter_upwards [hD] with ν hν
    exact Finset.prod_congr rfl fun j _ ↦ ENNReal.ofReal_toReal
      ((hle ν hν (w j)).trans_lt ENNReal.one_lt_top).ne
  intro n w
  rw [hmoment w]
  clear hmoment
  induction n with
  | zero =>
    have := isProbabilityMeasure_blackwellMacQueen hα H 0
    have hpi : Set.univ.pi (A ∘ w) = Set.univ := by
      ext xs
      simp only [Set.mem_univ_pi, Set.mem_univ, iff_true]
      intro i
      exact i.elim0
    simp [hpi]
  | succ n ih =>
    rw [blackwellMacQueen_partition_succ hα H A hA hdisj w,
      lintegral_dirichletMeasure_word_succ ha w, ih (w ∘ Fin.castSucc), hsum]
    rfl

end

end ProbabilityTheory
