/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- The statement of `einsiedler_katok_lindenstrauss` (including its docstring) and the list of
references of this file are taken from `LeanEval.Dynamics.EinsiedlerKatokLindenstrauss` in
leanprover/lean-eval at 38361be884302c7edce1908c4aef8296eb2cb27e, manifest
`manifests/problems/einsiedler_katok_lindenstrauss.toml`, rev 1, submitter Junyan Xu. Copyright 2026
Lean FRO, LLC. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). The statement was namespaced and converted to a
Batteries `theorem_wanted` in ATLAS, its helper `distToNearestInt` was replaced by the identical
shared definition `MetaMathlibExt.distToNearestInt`, and it was then moved here and proved. The
mathematics of the statement is unchanged. The section "Background" below follows the module
description of that source. The proof and its supporting declarations are formalized here.
-/
module

public import Mathlib
public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.Dynamics.Ergodic.ExtremeInvariant
public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero
public import MathlibExt.Dynamics.TopologicalEntropy.Compact
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
public import MathlibExt.MeasureTheory.Measure.MarkovKakutaniProbability
public import MathlibExt.Dynamics.Ergodic.VariationalPrinciple
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Lattices
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.EntropySemicontinuity
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Rigidity
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.RootReduction

/-!
# Smallness of the set of exceptions to Littlewood's conjecture

Littlewood's conjecture says that `liminf n ‖nα‖ ‖nβ‖ = 0` for all real numbers `α` and `β`, where
`‖x‖` is the distance from `x` to the nearest integer. The theorem of Einsiedler, Katok and
Lindenstrauss proved in this file says that the pairs `(α, β)` for which this fails form a set of
Hausdorff dimension zero (`einsiedler_katok_lindenstrauss`).

## Outline of the proof

Let `X = SL₃(ℝ)/SL₃(ℤ)` be the space of unimodular lattices in `ℝ³`, `A` the group of positive
diagonal matrices of determinant one, and `U_{ij}` the root subgroups.

1. The exceptional pairs are covered by countably many sets whose lattices avoid short vectors under
   a cone in `A` (`EinsiedlerKatokLindenstrauss.Internal.Lattices`).
2. If one of these sets had positive dimension, the regular element `a = diag(e⁻³, e, e²)` would
   have positive topological entropy on a compact set of lattices, so it would have an invariant
   probability measure of positive entropy (`exists_measure_of_topologicalEntropy_pos`). Upper
   semicontinuity and Markov–Kakutani give an `A`-invariant probability measure of positive
   `a`-entropy. Taking an extreme entropy maximizer gives an `A`-ergodic one, carried by a compact
   `A`-invariant subset of `K δ`, the set of lattices without nonzero vectors of sup norm `< δ`, for
   some `δ > 0`.
3. For such a measure the entropy of a regular element of `A`, one with three distinct entries,
   vanishes exactly when the root subgroups that it contracts are trivial. So positive entropy gives
   either nontrivial root subgroups `U_{ij}` and `U_{jk}` with `i, j, k` distinct, or exactly one
   opposite pair of them (`EinsiedlerKatokLindenstrauss.Internal.RootReduction`).
4. The first case is impossible by a commutator argument
   (`EinsiedlerKatokLindenstrauss.Internal.ChainCase`), the second by a shearing argument
   (`EinsiedlerKatokLindenstrauss.Internal.LowEntropy`).

The route is that of the first reference below, Theorem 1.5, with §§2–5 for the measures and §§8–11
for the passage from dimension to entropy. Its classification of measures (Theorem 1.3) is not
proved here, nor is its Corollary 1.4 on compactly supported measures in full. For `SL₃`,
`false_of_entropy_pos` excludes positive entropy of a *regular* element of `A` for an `A`-invariant,
`A`-ergodic probability measure carried by a compact `A`-invariant subset of `K δ` with `δ > 0`.

## Background

Littlewood made his conjecture in the 1930s. The theorem belongs to the theory of measure rigidity,
which has its origins in work of Furstenberg. Conjectures of Margulis, of Furstenberg and
of Katok include the case of the group `A` of positive diagonal matrices acting on `SLₖ(ℝ)/SLₖ(ℤ)`,
`k ≥ 3`: every `A`-invariant ergodic probability measure should be homogeneous, that is, the
invariant measure on one closed orbit of a closed connected group containing `A`. Einsiedler, Katok
and Lindenstrauss proved this for measures that give positive entropy to some one-parameter subgroup
of `A`.

## References

The first reference is the source of the proof; the other two are background.

* M. Einsiedler, A. Katok, and E. Lindenstrauss, ‘Invariant measures and the set of
  exceptions to Littlewood’s conjecture’, Ann. of Math. (2) 164 (2006), no. 2, 513–560.

* Venkatesh, Akshay (2008). "The work of Einsiedler, Katok and Lindenstrauss on the Littlewood
  conjecture". Bulletin of the American Mathematical Society. 45 (1): 117–134.
  https://doi.org/10.1090/S0273-0979-07-01194-9.

* Manfred Einsiedler, Thomas Ward. Ergodic Theory: with a view towards Number Theory (GTM 259).
  London: Springer. 2010. https://doi.org/10.1007/978-0-85729-021-2
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss

open MetaMathlibExt (distToNearestInt)
open MeasureTheory Filter Topology Set
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy (ksEntropy)
open scoped ENNReal Matrix
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal
open MathlibExt.MarkovKakutaniProbability
open MathlibExt.Dynamics.Ergodic.VariationalPrinciple
open MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal
open MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

/-- The closed unit square `Icc 0 1 ×ˢ Icc 0 1`. -/
local notation "unitSquare" => SProd.sprod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)

/-- For infinitely many `n`, every finite cover of `F` by sets of diameter at most `exp (-n)` has
more than `exp (n κ)` members. -/
private def ManyPoints (F : Set (ℝ × ℝ)) (κ : ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∀ T : Finset (Set (ℝ × ℝ)), F ⊆ ⋃₀ (T : Set (Set (ℝ × ℝ))) →
    (∀ t ∈ T, Metric.ediam t ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))) →
      Real.exp (n * κ) < T.card

private theorem manyPoints_of_lt_dimH {F : Set (ℝ × ℝ)} {κ : ℝ} (h : ENNReal.ofReal κ < dimH F) :
    ManyPoints F κ := by
  obtain ⟨d, hd0, hκd, hdF⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hκd' : κ < d := by
    by_contra hc
    push Not at hc
    exact (ENNReal.ofReal_le_ofReal hc).not_gt hκd
  by_contra hmp
  rw [ManyPoints, Filter.not_frequently] at hmp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmp
  have hT : ∀ n ≥ N, ∃ T : Finset (Set (ℝ × ℝ)), F ⊆ ⋃₀ (T : Set (Set (ℝ × ℝ))) ∧
      (∀ t ∈ T, Metric.ediam t ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))) ∧
      (T.card : ℝ) ≤ Real.exp (n * κ) := by
    intro n hn
    have := hN n hn
    push Not at this
    obtain ⟨T, h1, h2, h3⟩ := this
    exact ⟨T, h1, h2, h3⟩
  choose! T hTcov hTdiam hTcard using hT
  have hr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using ENNReal.tendsto_ofReal this
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * (d - κ)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (d - κ))) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hκd')))).congr fun n ↦ ?_
      simp [neg_mul]
    simpa using ENNReal.tendsto_ofReal h1
  have hμ : μH[d] F = 0 := by
    refine le_antisymm ?_ zero_le
    calc μH[d] F ≤ liminf (fun n ↦ ∑ i : ↥(T n), Metric.ediam (i : Set (ℝ × ℝ)) ^ d) atTop :=
          Measure.hausdorffMeasure_le_liminf_sum d F
            (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ)))) hr
            (fun (n : ℕ) (i : ↥(T n)) ↦ (i : Set (ℝ × ℝ)))
            (eventually_atTop.2 ⟨N, fun n hn i ↦ hTdiam n hn i i.2⟩)
            (eventually_atTop.2 ⟨N, fun n hn x hx ↦ by
              obtain ⟨t, ht, hxt⟩ := hTcov n hn hx
              exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩⟩)
      _ ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * (d - κ)))) atTop := by
          refine liminf_le_liminf (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
          calc ∑ i : ↥(T n), Metric.ediam (i : Set (ℝ × ℝ)) ^ d
              ≤ ∑ _i : ↥(T n), ENNReal.ofReal (Real.exp (-(n : ℝ))) ^ d :=
                Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hTdiam n hn i i.2) hd0
            _ = ((T n).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ))) ^ d := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            _ ≤ ENNReal.ofReal (Real.exp (n * κ)) * ENNReal.ofReal (Real.exp (-(n : ℝ))) ^ d := by
                gcongr
                rw [← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal (hTcard n hn)
            _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * (d - κ))) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hd0,
                  ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_add]
                congr 2
                ring
      _ = 0 := hlim.liminf_eq
  have hle : dimH F ≤ ENNReal.ofReal d := by
    have h1 := dimH_le_of_hausdorffMeasure_ne_top (s := F) (d := d.toNNReal) (by
      rw [Real.coe_toNNReal d hd0, hμ]
      exact ENNReal.zero_ne_top)
    exact h1
  exact absurd hdF (not_lt.2 hle)

/-- Lattices whose forward cone orbit stays in `K δ`. -/
private def Kplus (δ : ℝ) : Set X := {x | ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → aG s t • x ∈ K δ}

private theorem Kplus_subset_K (δ : ℝ) : Kplus δ ⊆ K δ := by
  intro x hx
  have h := hx 0 0 le_rfl le_rfl
  rwa [aG_zero_zero, one_smul] at h

private theorem isClosed_Kplus (δ : ℝ) : IsClosed (Kplus δ) := by
  have : Kplus δ = ⋂ s : ℝ, ⋂ t : ℝ, ⋂ _ : 0 ≤ s, ⋂ _ : 0 ≤ t,
      (fun x : X ↦ aG s t • x) ⁻¹' K δ := by
    ext x
    simp [Kplus]
  rw [this]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ (isClosed_K δ).preimage (continuous_const_smul _)

private theorem isCompact_Kplus {δ : ℝ} (hδ : 0 < δ) : IsCompact (Kplus δ) :=
  (isCompact_K hδ).of_isClosed_subset (isClosed_Kplus δ) (Kplus_subset_K δ)

private theorem aG_smul_mem_Kplus {δ s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : X} (hx : x ∈ Kplus δ) :
    aG s t • x ∈ Kplus δ := by
  intro s' t' hs' ht'
  rw [smul_smul, aG_mul_aG]
  exact hx _ _ (by linarith) (by linarith)

private theorem mk_uG_mem_Kplus {δ : ℝ} {p : ℝ × ℝ} (hp : p ∈ boundedOrbitSet δ) :
    (QuotientGroup.mk (uG p) : X) ∈ Kplus δ := by
  intro s t hs ht
  refine ⟨aG s t * uG p, fun v hv ↦ ?_, rfl⟩
  have := hp s t hs ht v hv
  rwa [Matrix.SpecialLinearGroup.coe_mul]

/-- Pushing a probability measure forward by a diagonal element does not change the entropy of
another diagonal element (they commute). -/
private theorem ksEntropy_map_aG (ν : Measure X) [IsProbabilityMeasure ν] (s t s' t' : ℝ)
    [IsProbabilityMeasure (ν.map (fun x : X ↦ aG s' t' • x))] :
    ksEntropy (ν.map (fun x : X ↦ aG s' t' • x)) (fun x ↦ aG s t • x) =
      ksEntropy ν (fun x ↦ aG s t • x) := by
  have hmeas : Measurable (fun x : X ↦ aG s' t' • x) := (continuous_const_smul _).measurable
  let e : X ≃ᵐ X := (Homeomorph.smul (aG s' t')).toMeasurableEquiv
  have he : MeasurePreserving e ν (ν.map (fun x : X ↦ aG s' t' • x)) := hmeas.measurePreserving ν
  refine (MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy.ksEntropy_eq_of_isomorphic e he
    (continuous_const_smul _).measurable
    (continuous_const_smul _).measurable ?_).symm
  intro x
  change aG s' t' • aG s t • x = aG s t • aG s' t' • x
  rw [smul_smul, smul_smul, aG_mul_aG, aG_mul_aG, add_comm s', add_comm t']

/-- A forward-cone translate of a measure carried by `Kplus δ` is carried by `Kplus δ`. -/
private theorem map_aG_Kplus_compl {δ s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ν : Measure X)
    (hK : ν (Kplus δ)ᶜ = 0) : (ν.map (fun x : X ↦ aG s t • x)) (Kplus δ)ᶜ = 0 := by
  have hmeas : Measurable (fun x : X ↦ aG s t • x) := (continuous_const_smul _).measurable
  rw [Measure.map_apply hmeas (isClosed_Kplus δ).isOpen_compl.measurableSet]
  refine measure_mono_null (show (fun x : X ↦ aG s t • x) ⁻¹' (Kplus δ)ᶜ ⊆ (Kplus δ)ᶜ from
    fun x hx hxK ↦ hx (aG_smul_mem_Kplus hs ht hxK)) hK

/-- The restriction of `aG 1 2` to the forward-invariant set `Kplus δ`, compact when `δ > 0`. -/
private noncomputable def aKplus (δ : ℝ) : Kplus δ → Kplus δ :=
  fun x ↦ ⟨aG 1 2 • x.1, aG_smul_mem_Kplus zero_le_one zero_le_two x.2⟩

private theorem continuous_aKplus (δ : ℝ) : Continuous (aKplus δ) :=
  ((continuous_const_smul _).comp continuous_subtype_val).subtype_mk _

private theorem continuous_uG : Continuous (fun v : ℝ × ℝ ↦ uG v) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    first | exact continuous_const | exact continuous_fst | exact continuous_snd

/-- For `δ > 0`, every sufficiently small nonzero parameter `v` gives a translate `uG v` fixing no
point of `K δ`. -/
private theorem exists_radius_uG_smul_ne {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ y ∈ K δ, ∀ v : ℝ × ℝ, v ≠ 0 → ‖v‖ < r → uG v • y ≠ y := by
  obtain ⟨W, hW, hinj⟩ := exists_nhds_smul_injective (isCompact_K hδ)
  have h0 : uG 0 = 1 := by
    apply Subtype.ext
    change uMat 0 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uMat]
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), uG v ∈ W :=
    continuous_uG.continuousAt.preimage_mem_nhds (by rw [h0]; exact hW)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun y hy v hv hvr heq ↦ hv ?_⟩
  have h1 : uG v = 1 := hinj y hy _ (hball (by rwa [dist_zero_right])) 1 (mem_of_mem_nhds hW)
    (by rw [heq, one_smul])
  have h2 : uMat v = 1 := congrArg (fun g : G ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) h1
  exact Prod.ext (by simpa [uMat] using congrFun (congrFun h2 1) 0)
    (by simpa [uMat] using congrFun (congrFun h2 2) 0)

/-- Iterates of `aKplus δ` are the diagonal elements `aG k (2 k)`. -/
private theorem coe_aKplus_iterate (δ : ℝ) (k : ℕ) (x : Kplus δ) :
    (((aKplus δ)^[k] x : Kplus δ) : X) = aG k (2 * k) • (x : X) := by
  induction k with
  | zero => simp [aG_zero_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change aG 1 2 • (((aKplus δ)^[k] x : Kplus δ) : X) = _
    rw [ih, smul_smul, aG_mul_aG]
    push_cast
    congr 2 <;> ring

/-- The coordinate rescaling `(v₁, v₂) ↦ (exp (4 k) v₁, exp (5 k) v₂)`. -/
private noncomputable def stretch (k : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (4 * k) * v.1, Real.exp (5 * k) * v.2)

/-- Conjugating `uG v` by `aG k (2 k)` sends it to `uG (stretch k v)`. -/
private theorem aG_mul_uG (k : ℝ) (v : ℝ × ℝ) :
    aG k (2 * k) * uG v = uG (stretch k v) * aG k (2 * k) := by
  apply Subtype.ext
  change aMat k (2 * k) * uMat v = uMat (stretch k v) * aMat k (2 * k)
  have e1 : Real.exp k = Real.exp (4 * k) * Real.exp (-(k + 2 * k)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * k) = Real.exp (5 * k) * Real.exp (-(k + 2 * k)) := by
    rw [← Real.exp_add]; ring_nf
  ext i j
  rw [aMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> first
    | (change Real.exp k * v.1 = Real.exp (4 * k) * v.1 * Real.exp (-(k + 2 * k))
       rw [e1]
       ring)
    | (change Real.exp (2 * k) * v.2 = Real.exp (5 * k) * v.2 * Real.exp (-(k + 2 * k))
       rw [e2]
       ring)
    | simp [uMat]

private theorem le_norm_stretch {k : ℝ} (hk : 0 ≤ k) (v : ℝ × ℝ) :
    Real.exp (3 * k) * ‖v‖ ≤ ‖stretch k v‖ := by
  have h1 : Real.exp (3 * k) ≤ Real.exp (4 * k) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (3 * k) ≤ Real.exp (5 * k) := Real.exp_le_exp.2 (by linarith)
  rw [Prod.norm_def, Prod.norm_def, stretch, norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases max_choice ‖v.1‖ ‖v.2‖ with h | h <;> rw [h]
  · exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (le_max_right _ _)

private theorem norm_stretch_succ_le (k : ℝ) (v : ℝ × ℝ) :
    ‖stretch (k + 1) v‖ ≤ Real.exp 5 * ‖stretch k v‖ := by
  have h1 : Real.exp (4 * (k + 1)) ≤ Real.exp 5 * Real.exp (4 * k) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (5 * (k + 1)) = Real.exp 5 * Real.exp (5 * k) := by
    rw [← Real.exp_add]; ring_nf
  rw [Prod.norm_def, Prod.norm_def, stretch, stretch]
  simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine max_le ?_ ?_
  · calc _ ≤ Real.exp 5 * (Real.exp (4 * k) * ‖v.1‖) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  · calc _ = Real.exp 5 * (Real.exp (5 * k) * ‖v.2‖) := by rw [← mul_assoc, h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

/-- For `δ > 0` and `a > 0`, the distance from `uG v • y` to `y`, in a metric compatible with the
topology, is bounded below by a positive constant, uniformly for `y ∈ K δ` and `a ≤ ‖v‖ ≤ b`,
provided no nonzero `v` of norm at most `b` fixes any such `y`. -/
private theorem exists_dist_uG_smul_ge {δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (ha : 0 < a)
    (hb : ∀ y ∈ K δ, ∀ v : ℝ × ℝ, v ≠ 0 → ‖v‖ ≤ b → uG v • y ≠ y) :
    ∃ ε > 0, ∀ y ∈ K δ, ∀ v : ℝ × ℝ, a ≤ ‖v‖ → ‖v‖ ≤ b →
      ε ≤ @dist X (TopologicalSpace.metrizableSpaceMetric X).toDist (uG v • y) y := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set S : Set (X × (ℝ × ℝ)) := K δ ×ˢ {v | a ≤ ‖v‖ ∧ ‖v‖ ≤ b} with hS
  have hScomp : IsCompact S := by
    refine (isCompact_K hδ).prod ?_
    have : {v : ℝ × ℝ | a ≤ ‖v‖ ∧ ‖v‖ ≤ b} = Metric.closedBall 0 b ∩ {v | a ≤ ‖v‖} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      exact and_comm
    rw [this]
    exact (isCompact_closedBall 0 b).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : Continuous (fun p : X × (ℝ × ℝ) ↦ dist (uG p.2 • p.1) p.1) :=
    ((continuous_uG.comp continuous_snd).smul continuous_fst).dist continuous_fst
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun y hy v hav hvb ↦ ?_⟩
    have : (y, v) ∈ S := ⟨hy, hav, hvb⟩
    rw [hSe] at this
    exact absurd this (Set.notMem_empty _)
  obtain ⟨⟨y₀, v₀⟩, hp₀, hmin⟩ := hScomp.exists_isMinOn hSne hcont.continuousOn
  refine ⟨dist (uG v₀ • y₀) y₀, ?_, fun y hy v hav hvb ↦ ?_⟩
  · obtain ⟨hy₀, hav₀, hvb₀⟩ := hp₀
    have hv₀ : v₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hav₀
      linarith
    exact dist_pos.2 (hb y₀ hy₀ v₀ hv₀ hvb₀)
  · exact (isMinOn_iff.1 hmin) (y, v) ⟨hy, hav, hvb⟩

/-- Let `F` be a subset of the unit square with `ManyPoints F κ`. For every threshold `ρ₀ > 0` and
every smaller rate `κ' < κ`, some subset `F'` of `F` with all pairwise distances below `ρ₀`
satisfies `ManyPoints F' κ'`. -/
private theorem manyPoints_localize {F : Set (ℝ × ℝ)} (hF : F ⊆ unitSquare) {κ κ' ρ₀ : ℝ}
    (hκ' : κ' < κ) (hρ₀ : 0 < ρ₀) (h : ManyPoints F κ) :
    ∃ F' ⊆ F, (∀ p ∈ F', ∀ q ∈ F', ‖p - q‖ < ρ₀) ∧ ManyPoints F' κ' := by
  classical
  set s : ℝ := ρ₀ / 2 with hs
  have hs0 : 0 < s := by positivity
  set M : ℕ := ⌊1 / s⌋₊ + 1 with hM
  set I : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M with hI
  set piece : ℕ × ℕ → Set (ℝ × ℝ) :=
    fun ij ↦ F ∩ {p | ⌊p.1 / s⌋₊ = ij.1 ∧ ⌊p.2 / s⌋₊ = ij.2} with hpiece
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ⌊a / s⌋₊ = ⌊b / s⌋₊ → |a - b| < s := by
    intro a b ha hb hab
    have h1 := Nat.floor_le (div_nonneg ha hs0.le)
    have h2 := Nat.lt_floor_add_one (a / s)
    have h3 := Nat.floor_le (div_nonneg hb hs0.le)
    have h4 := Nat.lt_floor_add_one (b / s)
    rw [hab] at h1 h2
    have h5 : |a / s - b / s| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hs0, div_lt_one hs0] at h5
    exact h5
  have hsmall : ∀ ij, ∀ p ∈ piece ij, ∀ q ∈ piece ij, ‖p - q‖ < ρ₀ := by
    rintro ⟨i, j⟩ p ⟨hpF, hp1, hp2⟩ q ⟨hqF, hq1, hq2⟩
    have hp0 := hF hpF
    have hq0 := hF hqF
    have e1 := key p.1 q.1 hp0.1.1 hq0.1.1 (hp1.trans hq1.symm)
    have e2 := key p.2 q.2 hp0.2.1 hq0.2.1 (hp2.trans hq2.symm)
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
      max_lt_iff]
    constructor <;> linarith
  have hcover : ∀ p ∈ F, ∃ ij ∈ I, p ∈ piece ij := by
    intro p hp
    have hp0 := hF hp
    refine ⟨(⌊p.1 / s⌋₊, ⌊p.2 / s⌋₊), Finset.mem_product.2 ⟨Finset.mem_range.2 ?_,
      Finset.mem_range.2 ?_⟩, hp, rfl, rfl⟩
    · have := Nat.floor_le_floor (div_le_div_of_nonneg_right hp0.1.2 hs0.le)
      omega
    · have := Nat.floor_le_floor (div_le_div_of_nonneg_right hp0.2.2 hs0.le)
      omega
  by_contra hcon
  push Not at hcon
  have hev : ∀ ij ∈ I, ∀ᶠ n : ℕ in atTop,
      ∃ T : Finset (Set (ℝ × ℝ)), piece ij ⊆ ⋃₀ (T : Set (Set (ℝ × ℝ))) ∧
        (∀ t ∈ T, Metric.ediam t ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))) ∧
        (T.card : ℝ) ≤ Real.exp (n * κ') := by
    intro ij _
    have h1 := hcon (piece ij) Set.inter_subset_left (hsmall ij)
    rw [ManyPoints, Filter.not_frequently] at h1
    refine h1.mono fun n hn ↦ ?_
    push Not at hn
    exact hn
  have hall := (Filter.eventually_all_finset I).2 hev
  have hgrow : ∀ᶠ n : ℕ in atTop,
      ((I.card : ℕ) : ℝ) * Real.exp (n * κ') ≤ Real.exp (n * κ) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.exp (n * (κ - κ'))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hκ'))
    refine (ht.eventually_ge_atTop ((I.card : ℕ) : ℝ)).mono fun n hn ↦ ?_
    have h2 : Real.exp (n * κ) = Real.exp (n * (κ - κ')) * Real.exp (n * κ') := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
  obtain ⟨n, hnF, hnall, hngrow⟩ := (h.and_eventually (hall.and hgrow)).exists
  choose! T hTcov hTdiam hTcard using hnall
  set T' : Finset (Set (ℝ × ℝ)) := I.biUnion T with hT'
  have hT'cov : F ⊆ ⋃₀ (T' : Set (Set (ℝ × ℝ))) := by
    intro p hp
    obtain ⟨ij, hij, hpij⟩ := hcover p hp
    obtain ⟨t, ht, hpt⟩ := hTcov ij hij hpij
    exact ⟨t, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨ij, hij, ht⟩), hpt⟩
  have hT'diam : ∀ t ∈ T', Metric.ediam t ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    intro t ht
    obtain ⟨ij, hij, ht'⟩ := Finset.mem_biUnion.1 ht
    exact hTdiam ij hij t ht'
  have hcard : (T'.card : ℝ) ≤ ((I.card : ℕ) : ℝ) * Real.exp (n * κ') := by
    calc (T'.card : ℝ) ≤ ∑ ij ∈ I, ((T ij).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ I, Real.exp (n * κ') := Finset.sum_le_sum fun ij hij ↦ hTcard ij hij
      _ = ((I.card : ℕ) : ℝ) * Real.exp (n * κ') := by rw [Finset.sum_const, nsmul_eq_mul]
  have := hnF T' hT'cov hT'diam
  linarith

/-- Large covering numbers give large separated sets. -/
private theorem exists_separated_of_manyPoints {F : Set (ℝ × ℝ)} {κ : ℝ} (h : ManyPoints F κ) :
    ∃ᶠ n : ℕ in atTop, ∃ S : Finset (ℝ × ℝ), (↑S : Set (ℝ × ℝ)) ⊆ F ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Real.exp (-(n : ℝ)) / 4 ≤ ‖p - q‖) ∧
      Real.exp (n * κ) < S.card := by
  classical
  refine h.mono fun n hn ↦ ?_
  set ρ : ℝ := Real.exp (-(n : ℝ)) / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set U : SetRel (ℝ × ℝ) (ℝ × ℝ) := {p | ‖p.1 - p.2‖ < ρ} with hU
  have : U.IsRefl := ⟨fun x ↦ by
    change ‖x - x‖ < ρ
    rw [sub_self, norm_zero]
    exact hρ0⟩
  have : U.IsSymm := ⟨fun x y hxy ↦ by
    change ‖y - x‖ < ρ
    rw [norm_sub_rev]
    exact hxy⟩
  have hcov : ∀ s : Finset (ℝ × ℝ), Dynamics.IsDynCoverOf id F (U.comp U) 1 s →
      Real.exp (n * κ) < s.card := by
    intro s hs
    set T : Finset (Set (ℝ × ℝ)) := s.image (fun y ↦ {x | ‖x - y‖ < 2 * ρ}) with hT
    have hFT : F ⊆ ⋃₀ (T : Set (Set (ℝ × ℝ))) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hs hx
      have hxy' : (x, y) ∈ U.comp U := by
        have := hxy
        rwa [Dynamics.dynEntourage_one] at this
      obtain ⟨z, hxz, hzy⟩ := hxy'
      refine ⟨{x | ‖x - y‖ < 2 * ρ}, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy), ?_⟩
      have h1 : ‖x - z‖ < ρ := hxz
      have h2 : ‖z - y‖ < ρ := hzy
      have := norm_sub_le_norm_sub_add_norm_sub x z y
      change ‖x - y‖ < 2 * ρ
      linarith
    have hdiam : ∀ t ∈ T, Metric.ediam t ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
      intro t ht
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ht
      refine Metric.ediam_le_iff.2 fun a ha b hb ↦ ?_
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have ha' : ‖a - y‖ < 2 * ρ := ha
      have hb' : ‖b - y‖ < 2 * ρ := hb
      have h3 := norm_sub_le_norm_sub_add_norm_sub a y b
      rw [norm_sub_rev y b] at h3
      rw [dist_eq_norm]
      rw [hρ] at ha' hb'
      linarith
    exact (hn T hFT hdiam).trans_le (by exact_mod_cast Finset.card_image_le)
  set m : ℕ := ⌊Real.exp (n * κ)⌋₊ + 1 with hm
  have hm1 : Real.exp (n * κ) < m := by
    rw [hm]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmle : (m : ℕ∞) ≤ Dynamics.coverMincard id F (U.comp U) 1 := by
    refine le_iInf₂ fun s hs ↦ ?_
    have := hcov s hs
    have hms : m ≤ s.card := by
      rw [hm]
      have h1 : ⌊Real.exp (n * κ)⌋₊ < s.card := Nat.floor_lt (Real.exp_pos _).le |>.2 this
      omega
    exact_mod_cast hms
  have hmnet := hmle.trans (Dynamics.coverMincard_le_netMaxcard id F 1)
  have hlt : ((m - 1 : ℕ) : ℕ∞) < Dynamics.netMaxcard id F U 1 :=
    lt_of_lt_of_le (by exact_mod_cast (show m - 1 < m by omega)) hmnet
  rw [Dynamics.netMaxcard] at hlt
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hSnet, hScard⟩ := lt_iSup_iff.1 hS
  have hScard' : m ≤ S.card := by
    have : m - 1 < S.card := by exact_mod_cast hScard
    omega
  refine ⟨S, hSnet.1, fun p hp q hq hpq ↦ ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hdisj := hSnet.2 (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq
    have h1 : q ∈ (Dynamics.dynEntourage id U 1).inv.ball p := by
      change (p, q) ∈ Dynamics.dynEntourage id U 1
      rw [Dynamics.dynEntourage_one]
      exact hcon
    have h2 : q ∈ (Dynamics.dynEntourage id U 1).inv.ball q := by
      change (q, q) ∈ Dynamics.dynEntourage id U 1
      rw [Dynamics.dynEntourage_one]
      exact SetRel.refl U q
    exact Set.disjoint_left.1 hdisj h1 h2
  · exact hm1.trans_le (by exact_mod_cast hScard')

private theorem uG_mul_uG (v w : ℝ × ℝ) : uG v * uG w = uG (v + w) := by
  apply Subtype.ext
  change uMat v * uMat w = uMat (v + w)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uMat, Matrix.mul_apply, Fin.sum_univ_three]

/-- For `δ, κ > 0`, `ManyPoints (boundedOrbitSet δ ∩ unitSquare) κ` gives positive topological
entropy of `aG 1 2` on `Kplus δ`: after localization to a sufficiently small piece, points separated
by at least `exp (-n) / 4` give lattices whose orbits separate before time `n`, for arbitrarily
large `n`. -/
private theorem topologicalEntropy_pos_of_manyPoints {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    [CompactSpace (Kplus δ)] (h : ManyPoints (boundedOrbitSet δ ∩ unitSquare) κ) :
    0 < Dynamics.topologicalEntropy (aKplus δ) := by
  classical
  let dX : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨r, hr, hrad⟩ := exists_radius_uG_smul_ne hδ
  have he3 : 0 < Real.exp 5 := Real.exp_pos 5
  set ρ₀ : ℝ := r / (2 * Real.exp 5) with hρ₀
  have hρ₀pos : 0 < ρ₀ := by positivity
  have hρ₀r : Real.exp 5 * ρ₀ = r / 2 := by rw [hρ₀]; field_simp
  obtain ⟨ε, hε, hsep⟩ := exists_dist_uG_smul_ge hδ hρ₀pos (b := r / 2)
    (fun y hy v hv hvb ↦ hrad y hy v hv (by linarith))
  obtain ⟨F', hF'F, hF'diam, hF'⟩ :=
    manyPoints_localize Set.inter_subset_right (half_lt_self hκ) hρ₀pos h
  have hsepS := exists_separated_of_manyPoints hF'
  set U : SetRel (Kplus δ) (Kplus δ) := {p | dist p.1 p.2 < ε / 2} with hU
  have hUu : U ∈ uniformity (Kplus δ) := Metric.dist_mem_uniformity (by positivity)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ρ₀ ≤ Real.exp (3 * ((n : ℝ) - 1)) * (Real.exp (-(n : ℝ)) / 4) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * ρ₀ + 2)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn' : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
    have heq : Real.exp (3 * ((n : ℝ) - 1)) * (Real.exp (-(n : ℝ)) / 4) =
        Real.exp (2 * n - 3) / 4 := by
      rw [mul_div_assoc', ← Real.exp_add]
      ring_nf
    rw [heq]
    have := Real.add_one_le_exp (2 * (n : ℝ) - 3)
    linarith
  have hfreq : ∃ᶠ n : ℕ in atTop, EReal.exp (((κ / 2 : ℝ) : EReal) * n) ≤
      ((Dynamics.netMaxcard (aKplus δ) Set.univ U n : ℕ∞) : ℝ≥0∞) := by
    refine (hsepS.and_eventually (eventually_ge_atTop (max N₀ 1))).mono fun n hn ↦ ?_
    obtain ⟨⟨S, hSF, hSsep, hScard⟩, hnN⟩ := hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hnN
    have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hnN
    have hmemK : ∀ p ∈ S, (QuotientGroup.mk (uG p) : X) ∈ Kplus δ := fun p hp ↦
      mk_uG_mem_Kplus (hF'F (hSF hp)).1
    let f : S → Kplus δ := fun p ↦ ⟨QuotientGroup.mk (uG p.1), hmemK p.1 p.2⟩
    have hgood : ∀ p q : S, p ≠ q → ∃ k < n,
        ε ≤ dist ((aKplus δ)^[k] (f p)) ((aKplus δ)^[k] (f q)) := by
      intro p q hpq
      set w : ℝ × ℝ := q.1 - p.1 with hw
      have hw1 : Real.exp (-(n : ℝ)) / 4 ≤ ‖w‖ :=
        hSsep q.1 q.2 p.1 p.2 (fun h ↦ hpq (Subtype.ext h.symm))
      have hw2 : ‖w‖ < ρ₀ := hF'diam _ (hSF q.2) _ (hSF p.2)
      have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw1
      have hlarge : ρ₀ ≤ ‖stretch ((n - 1 : ℕ) : ℝ) w‖ := by
        refine le_trans ?_ (le_norm_stretch (Nat.cast_nonneg _) w)
        rw [Nat.cast_sub hn1, Nat.cast_one]
        exact (hN₀ n hnN₀).trans (mul_le_mul_of_nonneg_left hw1 (Real.exp_pos _).le)
      have hex : ∃ k : ℕ, ρ₀ ≤ ‖stretch (k : ℝ) w‖ := ⟨n - 1, hlarge⟩
      have hk1 : ρ₀ ≤ ‖stretch ((Nat.find hex : ℕ) : ℝ) w‖ := Nat.find_spec hex
      have hkn : Nat.find hex < n := by
        have := Nat.find_min' hex hlarge
        omega
      have hk2 : ‖stretch ((Nat.find hex : ℕ) : ℝ) w‖ ≤ r / 2 := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hk0
        · exfalso
          rw [hk0] at hk1
          simp only [stretch, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hk1
          linarith
        · have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
          push Not at hlt
          rw [Nat.cast_sub hk0, Nat.cast_one] at hlt
          have hstep := norm_stretch_succ_le (((Nat.find hex : ℕ) : ℝ) - 1) w
          rw [sub_add_cancel] at hstep
          rw [← hρ₀r]
          exact hstep.trans (mul_le_mul_of_nonneg_left hlt.le he3.le)
      set k := Nat.find hex with hk
      refine ⟨k, hkn, ?_⟩
      have hyk : (((aKplus δ)^[k] (f q) : Kplus δ) : X) =
          uG (stretch k w) • (((aKplus δ)^[k] (f p) : Kplus δ) : X) := by
        rw [coe_aKplus_iterate, coe_aKplus_iterate]
        change QuotientGroup.mk (aG k (2 * k) * uG q.1) =
          QuotientGroup.mk (uG (stretch k w) * (aG k (2 * k) * uG p.1))
        congr 1
        rw [← mul_assoc, ← aG_mul_uG, mul_assoc, uG_mul_uG, hw, sub_add_cancel]
      have hyK : (((aKplus δ)^[k] (f p) : Kplus δ) : X) ∈ K δ :=
        Kplus_subset_K δ ((aKplus δ)^[k] (f p)).2
      have hd := hsep _ hyK (stretch k w) hk1 hk2
      rw [← hyk] at hd
      rw [Subtype.dist_eq, dist_comm]
      exact hd
    have hinj : Function.Injective f := by
      intro p q hpq
      by_contra hne
      obtain ⟨k, -, hk⟩ := hgood p q hne
      rw [hpq, dist_self] at hk
      linarith
    set E : Finset (Kplus δ) := S.attach.image f with hE
    have hnetE : Dynamics.IsDynNetIn (aKplus δ) Set.univ U n (E : Set (Kplus δ)) := by
      refine ⟨Set.subset_univ _, ?_⟩
      intro x hx x' hx' hxx'
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx')
      have hpq : p ≠ q := fun h ↦ hxx' (by rw [h])
      obtain ⟨k, hkn, hk⟩ := hgood p q hpq
      refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
      have h1 : (f p, z) ∈ Dynamics.dynEntourage (aKplus δ) U n := hz
      have h2 : (f q, z) ∈ Dynamics.dynEntourage (aKplus δ) U n := hz'
      rw [Dynamics.mem_dynEntourage] at h1 h2
      have d1 : dist ((aKplus δ)^[k] (f p)) ((aKplus δ)^[k] z) < ε / 2 := h1 k hkn
      have d2 : dist ((aKplus δ)^[k] (f q)) ((aKplus δ)^[k] z) < ε / 2 := h2 k hkn
      have := dist_triangle_right ((aKplus δ)^[k] (f p)) ((aKplus δ)^[k] (f q))
        ((aKplus δ)^[k] z)
      linarith
    have hcardE : E.card = S.card := by
      rw [hE, Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hle := hnetE.card_le_netMaxcard
    rw [hcardE] at hle
    have h1 : EReal.exp (((κ / 2 : ℝ) : EReal) * n) = ENNReal.ofReal (Real.exp (κ / 2 * n)) := by
      rw [show (((κ / 2 : ℝ) : EReal) * (n : EReal)) = ((κ / 2 * n : ℝ) : EReal) by norm_cast,
        EReal.exp_coe]
    rw [h1]
    calc ENNReal.ofReal (Real.exp (κ / 2 * n)) ≤ (S.card : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_comm]
          exact hScard.le
      _ = ((S.card : ℕ∞) : ℝ≥0∞) := by simp
      _ ≤ _ := ENat.toENNReal_le.2 hle
  have hent : ((κ / 2 : ℝ) : EReal) ≤ Dynamics.netEntropyEntourage (aKplus δ) Set.univ U :=
    Frequently.le_expGrowthSup hfreq
  have hcov : Dynamics.netEntropyEntourage (aKplus δ) Set.univ U ≤
      Dynamics.coverEntropy (aKplus δ) Set.univ := by
    rw [Dynamics.coverEntropy_eq_iSup_netEntropyEntourage]
    exact le_iSup₂ (f := fun U _ ↦ Dynamics.netEntropyEntourage (aKplus δ) Set.univ U) U hUu
  rw [← Dynamics.coverEntropy_eq_topologicalEntropy (inferInstance : UniformSpace (Kplus δ)) rfl]
  calc (0 : EReal) < ((κ / 2 : ℝ) : EReal) := EReal.coe_pos.2 (half_pos hκ)
    _ ≤ _ := hent.trans hcov

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy in
/-- For `δ, κ > 0`, `ManyPoints (boundedOrbitSet δ ∩ unitSquare) κ` gives an `aG 1 2`-invariant
probability measure carried by `Kplus δ` with positive `aG 1 2`-entropy: an invariant measure of the
restriction to `Kplus δ`, carried over to `X`. -/
private theorem exists_aInvariant_of_manyPoints {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (h : ManyPoints (boundedOrbitSet δ ∩ unitSquare) κ) :
    ∃ ν : Measure X, ∃ _ : IsProbabilityMeasure ν, ν (Kplus δ)ᶜ = 0 ∧
      MeasurePreserving (fun x : X ↦ aG 1 2 • x) ν ν ∧
      0 < ksEntropy ν (fun x : X ↦ aG 1 2 • x) := by
  classical
  have : CompactSpace (Kplus δ) := isCompact_iff_compactSpace.1 (isCompact_Kplus hδ)
  obtain ⟨μ', hμ'p, hinv', hent'⟩ := exists_measure_of_topologicalEntropy_pos
    (continuous_aKplus δ) (topologicalEntropy_pos_of_manyPoints hδ hκ h)
  have hval : Measurable (Subtype.val : Kplus δ → X) := measurable_subtype_coe
  set ν : Measure X := μ'.map Subtype.val with hν
  have hKm : MeasurableSet (Kplus δ) := (isClosed_Kplus δ).measurableSet
  have hνK : ν (Kplus δ)ᶜ = 0 := by
    rw [hν, Measure.map_apply hval hKm.compl]
    have : (Subtype.val : Kplus δ → X) ⁻¹' (Kplus δ)ᶜ = ∅ := by
      ext x
      simp
    rw [this, measure_empty]
  have hcomm : (fun x : X ↦ aG 1 2 • x) ∘ Subtype.val = Subtype.val ∘ aKplus δ := rfl
  have hνinv : MeasurePreserving (fun x : X ↦ aG 1 2 • x) ν ν := by
    refine ⟨(continuous_const_smul _).measurable, ?_⟩
    rw [hν, Measure.map_map (continuous_const_smul _).measurable hval, hcomm,
      ← Measure.map_map hval (continuous_aKplus δ).measurable, hinv'.map_eq]
  obtain ⟨x₀⟩ : Nonempty (Kplus δ) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := hμ'p.measure_univ
    rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at h1
    exact zero_ne_one h1
  set ρ : X → Kplus δ := fun x ↦ if hx : x ∈ Kplus δ then ⟨x, hx⟩ else x₀ with hρ
  have hρm : Measurable ρ := Measurable.dite measurable_id measurable_const hKm
  have hρval : ρ ∘ Subtype.val = id := by
    funext x
    simp [hρ, x.2]
  have hρν : MeasurePreserving ρ ν μ' :=
    ⟨hρm, by rw [hν, Measure.map_map hρm hval, hρval, Measure.map_id]⟩
  have hae : ∀ᵐ x ∂ν, x ∈ Kplus δ := measure_eq_zero_iff_ae_notMem.1 hνK |>.mono
    fun x hx ↦ not_not.1 hx
  have hiso : IsIsomorphicMod0 μ' (aKplus δ) ν (fun x ↦ aG 1 2 • x) := by
    refine ⟨Subtype.val, ρ, ⟨hval, rfl⟩, hρν, Eventually.of_forall fun x ↦ ?_, ?_,
      Eventually.of_forall fun x ↦ rfl, ?_⟩
    · simp [hρ, x.2]
    · filter_upwards [hae] with x hx
      simp [hρ, hx]
    · filter_upwards [hae] with x hx
      have hx' : aG 1 2 • x ∈ Kplus δ := aG_smul_mem_Kplus zero_le_one zero_le_two hx
      simp [hρ, hx, hx', aKplus]
  have hent := ksEntropy_eq_of_isIsomorphicMod0 hinv' hνinv hiso
  exact ⟨ν, inferInstance, hνK, hνinv, hent ▸ hent'⟩

/-- Lattices whose whole diagonal orbit stays in `K δ`. -/
private def Kcore (δ : ℝ) : Set X := {x | ∀ s t : ℝ, aG s t • x ∈ K δ}

private theorem isClosed_Kcore (δ : ℝ) : IsClosed (Kcore δ) := by
  have : Kcore δ = ⋂ s : ℝ, ⋂ t : ℝ, (fun x : X ↦ aG s t • x) ⁻¹' K δ := by
    ext x
    simp [Kcore]
  rw [this]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
    (isClosed_K δ).preimage (continuous_const_smul _)

private theorem isCompact_Kcore {δ : ℝ} (hδ : 0 < δ) : IsCompact (Kcore δ) := by
  refine (isCompact_K hδ).of_isClosed_subset (isClosed_Kcore δ) fun x hx ↦ ?_
  have h := hx 0 0
  rwa [aG_zero_zero, one_smul] at h

private theorem aG_smul_mem_Kcore {δ s t : ℝ} {x : X} (hx : x ∈ Kcore δ) :
    aG s t • x ∈ Kcore δ := by
  intro s' t'
  rw [smul_smul, aG_mul_aG]
  exact hx _ _

private theorem continuous_aG_smul (x : X) : Continuous (fun p : ℝ × ℝ ↦ aG p.1 p.2 • x) :=
  (continuous_smul (M := G) (X := X)).comp (continuous_aG.prodMk continuous_const)

private theorem mem_Kcore_of_rat {δ : ℝ} {x : X}
    (hx : ∀ q : ℚ × ℚ, aG (q.1 : ℝ) (q.2 : ℝ) • x ∈ K δ) : x ∈ Kcore δ := by
  have hcl : IsClosed ((fun p : ℝ × ℝ ↦ aG p.1 p.2 • x) ⁻¹' K δ) :=
    (isClosed_K δ).preimage (continuous_aG_smul x)
  have hdense : DenseRange (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hsub : Set.range (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ))) ⊆
      (fun p : ℝ × ℝ ↦ aG p.1 p.2 • x) ⁻¹' K δ := by
    rintro _ ⟨q, rfl⟩
    exact hx q
  have huniv : closure (Set.range (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ)))) ⊆
      (fun p : ℝ × ℝ ↦ aG p.1 p.2 • x) ⁻¹' K δ := hcl.closure_subset_iff.2 hsub
  rw [hdense.closure_range] at huniv
  refine fun s t ↦ ?_
  have hst : (s, t) ∈ (fun p : ℝ × ℝ ↦ aG p.1 p.2 • x) ⁻¹' K δ := huniv (Set.mem_univ (s, t))
  exact hst

private theorem measure_Kcore_eq_one {δ : ℝ} (μ : Measure X) [IsProbabilityMeasure μ]
    (hinv : ∀ s t : ℝ, MeasurePreserving (fun x : X ↦ aG s t • x) μ μ) (hK : μ (K δ) = 1) :
    μ (Kcore δ) = 1 := by
  have hKm : MeasurableSet (K δ) := (isClosed_K δ).measurableSet
  have hset : (⋂ q : ℚ × ℚ, (fun x : X ↦ aG q.1 q.2 • x) ⁻¹' K δ) ⊆ Kcore δ :=
    fun x hx ↦ mem_Kcore_of_rat fun q ↦ Set.mem_iInter.1 hx q
  have hnull : μ (⋂ q : ℚ × ℚ, (fun x : X ↦ aG q.1 q.2 • x) ⁻¹' K δ)ᶜ = 0 := by
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun q ↦ ?_
    rw [← Set.preimage_compl, (hinv q.1 q.2).measure_preimage hKm.compl.nullMeasurableSet]
    exact (prob_compl_eq_zero_iff hKm).2 hK
  have hm : MeasurableSet (⋂ q : ℚ × ℚ, (fun x : X ↦ aG q.1 q.2 • x) ⁻¹' K δ) :=
    MeasurableSet.iInter fun q ↦ hKm.preimage (continuous_const_smul _).measurable
  have h1 := (prob_compl_eq_zero_iff hm).1 hnull
  exact le_antisymm prob_le_one (h1 ▸ measure_mono hset)

open MathlibExt.Dynamics.Ergodic in
/-- Assume `δ > 0`. Upper semicontinuity of the entropy of `aG 1 2` on its invariant probability
measures carried by the compact forward-invariant set `Kplus δ`. -/
private theorem entropy_usc_Kplus {δ : ℝ} (hδ : 0 < δ) :
    UpperSemicontinuousOn
      (fun ν : ProbabilityMeasure X ↦ ksEntropy (ν : Measure X) (fun x ↦ aG 1 2 • x))
      {ν | (ν : Measure X) ∈ invariantProbabilityMeasures (fun _ : Unit ↦ fun x : X ↦ aG 1 2 • x) ∧
        (ν : Measure X) (Kplus δ) = 1} :=
  entropy_usc_of_mapsTo (isCompact_Kplus hδ) fun _ hx ↦ aG_smul_mem_Kplus zero_le_one zero_le_two hx

open MathlibExt.Dynamics.Ergodic in
/-- Assume `δ > 0`. Averaging over the forward cone turns an `aG 1 2`-invariant probability measure
of positive entropy carried by `Kplus δ` into an `A`-invariant one carried by `K δ`: a common fixed
point of the forward-cone pushforwards on the compact convex set of `aG 1 2`-invariant probability
measures carried by `Kplus δ` with at least the same entropy. -/
private theorem exists_AInv_of_aInvariant {δ : ℝ} (hδ : 0 < δ) (ν : Measure X)
    [IsProbabilityMeasure ν] (hK : ν (Kplus δ)ᶜ = 0)
    (hinv : MeasurePreserving (fun x : X ↦ aG 1 2 • x) ν ν)
    (hent : 0 < ksEntropy ν (fun x : X ↦ aG 1 2 • x)) :
    ∃ μ : Measure X, ∃ _ : IsProbabilityMeasure μ, μ (K δ)ᶜ = 0 ∧ AInv μ ∧
      0 < ksEntropy μ (fun x : X ↦ aG 1 2 • x) := by
  classical
  set T : X → X := fun x ↦ aG 1 2 • x with hT
  have hTc : Continuous T := continuous_const_smul _
  set h₀ := ksEntropy ν T with hh₀
  have hKm : MeasurableSet (Kplus δ) := (isClosed_Kplus δ).measurableSet
  set S : Set (Measure X) := {ρ | ρ ∈ invariantProbabilityMeasures (fun _ : Unit ↦ T) ∧
    ρ (Kplus δ) = 1 ∧ ∃ _ : IsProbabilityMeasure ρ, h₀ ≤ ksEntropy ρ T} with hS
  have hprob : ∀ ρ ∈ S, IsProbabilityMeasure ρ := fun ρ h ↦ h.1.2
  have hcomp : IsCompact {ρ : ProbabilityMeasure X | (ρ : Measure X) ∈ S} := by
    have hB : IsCompact {ρ : ProbabilityMeasure X | (ρ : Measure X) ∈
        invariantProbabilityMeasures (fun _ : Unit ↦ T) ∧ (ρ : Measure X) (Kplus δ) = 1} :=
      isCompact_setOf_invariant_measure_eq_one (fun _ ↦ hTc) (isCompact_Kplus hδ)
    obtain ⟨v, hv, hveq⟩ := (upperSemicontinuousOn_iff_preimage_Ici.1 (entropy_usc_Kplus hδ)) h₀
    have hset : {ρ : ProbabilityMeasure X | (ρ : Measure X) ∈ S} =
        {ρ : ProbabilityMeasure X | (ρ : Measure X) ∈
          invariantProbabilityMeasures (fun _ : Unit ↦ T) ∧ (ρ : Measure X) (Kplus δ) = 1} ∩
          (fun ρ : ProbabilityMeasure X ↦ ksEntropy (ρ : Measure X) T) ⁻¹' Set.Ici h₀ := by
      ext ρ
      constructor
      · rintro ⟨h1, h2, _, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, ρ.2, h3⟩
    rw [hset, hveq]
    exact hB.inter_right hv
  have hne : S.Nonempty :=
    ⟨ν, ⟨fun _ ↦ hinv, inferInstance⟩, (prob_compl_eq_zero_iff hKm).1 hK, inferInstance, le_rfl⟩
  have hconv : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ∀ a b : ℝ≥0∞, a + b = 1 → a • ρ₁ + b • ρ₂ ∈ S := by
    rintro ρ₁ ⟨⟨hi₁, hp₁⟩, hK₁, _, he₁⟩ ρ₂ ⟨⟨hi₂, hp₂⟩, hK₂, _, he₂⟩ a b hab
    have hpr : IsProbabilityMeasure (a • ρ₁ + b • ρ₂) := ⟨by
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
        Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]⟩
    refine ⟨⟨fun _ ↦ ⟨hTc.measurable, ?_⟩, hpr⟩, ?_, hpr, ?_⟩
    · rw [Measure.map_add _ _ hTc.measurable, Measure.map_smul, Measure.map_smul,
        (hi₁ ()).map_eq, (hi₂ ()).map_eq]
      all_goals exact hTc.measurable.aemeasurable
    · rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
        Pi.smul_apply, hK₁, hK₂, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
    · calc h₀ = a * h₀ + b * h₀ := by rw [← add_mul, hab, one_mul]
        _ ≤ a * ksEntropy ρ₁ T + b * ksEntropy ρ₂ T := by gcongr
        _ ≤ ksEntropy (a • ρ₁ + b • ρ₂) T := ksEntropy_concave_ge (hi₁ ()) (hi₂ ()) hab rfl
  set Φ : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2} → X → X := fun p x ↦ aG p.1.1 p.1.2 • x with hΦ
  have hΦc : ∀ p, Continuous (Φ p) := fun p ↦ continuous_const_smul _
  have hcomm : ∀ p q, Φ p ∘ Φ q = Φ q ∘ Φ p := by
    intro p q
    funext x
    simp only [hΦ, Function.comp_apply, smul_smul, aG_mul_aG, add_comm]
  have hTcomm : ∀ p, T ∘ Φ p = Φ p ∘ T := by
    intro p
    funext x
    simp only [hT, hΦ, Function.comp_apply, smul_smul, aG_mul_aG, add_comm]
  have hmaps : ∀ p, ∀ ρ ∈ S, ρ.map (Φ p) ∈ S := by
    rintro p ρ ⟨⟨hi, hp⟩, hKρ, _, he⟩
    have hpm : IsProbabilityMeasure (ρ.map (Φ p)) := inferInstance
    refine ⟨⟨fun _ ↦ ⟨hTc.measurable, ?_⟩, hpm⟩, ?_, hpm, ?_⟩
    · rw [Measure.map_map hTc.measurable (hΦc p).measurable, hTcomm p,
        ← Measure.map_map (hΦc p).measurable hTc.measurable, (hi ()).map_eq]
    · have := map_aG_Kplus_compl p.2.1 p.2.2 ρ ((prob_compl_eq_zero_iff hKm).2 hKρ)
      exact (prob_compl_eq_zero_iff hKm).1 this
    · have := ksEntropy_map_aG ρ 1 2 p.1.1 p.1.2
      rw [show ksEntropy (ρ.map (Φ p)) T = ksEntropy (ρ.map (fun x ↦ aG p.1.1 p.1.2 • x))
        (fun x ↦ aG 1 2 • x) from rfl, this]
      exact he
  obtain ⟨μ, hμS, hμfix⟩ := exists_common_fixed Φ hΦc hcomm hprob hcomp hne hconv hmaps
  obtain ⟨⟨hμi, hμp⟩, hμK, _, hμe⟩ := hμS
  refine ⟨μ, hμp, ?_, ?_, lt_of_lt_of_le hent hμe⟩
  · exact measure_mono_null (Set.compl_subset_compl.2 (Kplus_subset_K δ))
      ((prob_compl_eq_zero_iff hKm).2 hμK)
  · intro s t
    have hmeas : ∀ s' t' : ℝ, Measurable (fun x : X ↦ aG s' t' • x) := fun s' t' ↦
      (continuous_const_smul _).measurable
    have hfix : ∀ s' t' : ℝ, 0 ≤ s' → 0 ≤ t' → μ.map (fun x ↦ aG s' t' • x) = μ :=
      fun s' t' hs ht ↦ hμfix ⟨(s', t'), hs, ht⟩
    have hneg : ∀ s' t' : ℝ, 0 ≤ s' → 0 ≤ t' → μ.map (fun x ↦ aG (-s') (-t') • x) = μ := by
      intro s' t' hs ht
      conv_lhs => rw [← hfix s' t' hs ht]
      rw [Measure.map_map (hmeas _ _) (hmeas _ _)]
      have hid : (fun x : X ↦ aG (-s') (-t') • x) ∘ (fun x ↦ aG s' t' • x) = id := by
        funext x
        simp only [Function.comp_apply, smul_smul, aG_neg_mul, one_smul, id]
      rw [hid, Measure.map_id]
    refine ⟨hmeas s t, ?_⟩
    have e1 : max s 0 + -max (-s) 0 = s := by
      rw [← sub_eq_add_neg]; exact max_zero_sub_max_neg_zero_eq_self s
    have e2 : max t 0 + -max (-t) 0 = t := by
      rw [← sub_eq_add_neg]; exact max_zero_sub_max_neg_zero_eq_self t
    have hdecomp : (fun x : X ↦ aG s t • x) = (fun x ↦ aG (max s 0) (max t 0) • x) ∘
        (fun x ↦ aG (-max (-s) 0) (-max (-t) 0) • x) := by
      funext x
      simp only [Function.comp_apply, smul_smul, aG_mul_aG, e1, e2]
    rw [hdecomp, ← Measure.map_map (hmeas _ _) (hmeas _ _),
      hneg _ _ (le_max_right _ _) (le_max_right _ _),
      hfix _ _ (le_max_right _ _) (le_max_right _ _)]

/-- For `δ, κ > 0`, `ManyPoints (boundedOrbitSet δ ∩ unitSquare) κ` gives an `A`-invariant
probability measure carried by `K δ` with positive `aG 1 2`-entropy. -/
private theorem exists_invariant_measure_of_manyPoints {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (h : ManyPoints (boundedOrbitSet δ ∩ unitSquare) κ) :
    ∃ μ : Measure X, ∃ _ : IsProbabilityMeasure μ, μ (K δ)ᶜ = 0 ∧
      (∀ s t : ℝ, MeasurePreserving (fun x : X ↦ aG s t • x) μ μ) ∧
      0 < ksEntropy μ (fun x : X ↦ aG 1 2 • x) := by
  obtain ⟨ν, hν, hK, hinv, hent⟩ := exists_aInvariant_of_manyPoints hδ hκ h
  exact exists_AInv_of_aInvariant hδ ν hK hinv hent

/-- The diagonal action as a family of maps indexed by `ℝ × ℝ`. -/
private noncomputable def diagFlow : ℝ × ℝ → X → X := fun p x ↦ aG p.1 p.2 • x

open MathlibExt.Dynamics.Ergodic in
/-- Assume `δ > 0`. Upper semicontinuity of the entropy of `aG s t` on the `A`-invariant probability
measures carried by `K δ`, through the compact `A`-invariant core `Kcore δ`. -/
private theorem entropy_usc {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) :
    UpperSemicontinuousOn
      (fun ν : ProbabilityMeasure X ↦ ksEntropy (ν : Measure X) (fun x ↦ aG s t • x))
      {ν | (ν : Measure X) ∈ invariantProbabilityMeasures diagFlow ∧
        (ν : Measure X) (K δ) = 1} := by
  refine (entropy_usc_of_mapsTo (isCompact_Kcore hδ) fun _ hx ↦ aG_smul_mem_Kcore hx).mono ?_
  rintro ν ⟨⟨hinv, hp⟩, hK⟩
  exact ⟨⟨fun _ ↦ hinv (s, t), hp⟩, measure_Kcore_eq_one (ν : Measure X)
    (fun s' t' ↦ hinv (s', t')) hK⟩

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy in
/-- Assume `δ > 0`. The entropy of `aG s t` for an `A`-invariant probability measure carried by
`K δ` is finite: such a measure is carried by the compact invariant core `Kcore δ`, where a
partition into small pieces computes the entropy. -/
private theorem entropy_lt_top {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) (ν : Measure X)
    [IsProbabilityMeasure ν]
    (h : ∀ p, MeasurePreserving (diagFlow p) ν ν) (hK : ν (K δ) = 1) :
    ksEntropy ν (fun x ↦ aG s t • x) < ⊤ := by
  have hcore : ν (Kcore δ) = 1 := measure_Kcore_eq_one ν (fun s' t' ↦ h (s', t')) hK
  obtain ⟨ε₀, hε₀, hgen⟩ := exists_entropy_le_entropyRel (s := s) (t := t)
    (isCompact_Kcore hδ) (fun _ hx ↦ aG_smul_mem_Kcore hx)
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨r, P, hPm, hPd, hPu, hPdiam, -⟩ :=
    exists_partition_null_frontier_of_isCompact ν (isCompact_Kcore hδ) hε₀
  have hPpart : IsMeasurablePartition ν P :=
    isMeasurablePartition_of_exact ν hPm hPd hPu
  have hT : MeasurePreserving (fun x : X ↦ aG s t • x) ν ν := h (s, t)
  calc ksEntropy ν (fun x ↦ aG s t • x) ≤ entropyRel ν (fun x ↦ aG s t • x) P :=
        hgen r P hPm hPd hPu hPdiam ν hT hcore
    _ ≤ ENNReal.ofReal (partitionEntropy ν (iterateJoin (fun x : X ↦ aG s t • x) P 1) /
          ((1 : ℕ) : ℝ)) :=
        entropyRel_le_ofReal_div hT hPpart one_ne_zero
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- In `ℝ≥0∞`, if a convex combination with strictly positive weights of two values `≤ m < ∞` is at
least `m`, the first value is `m`. -/
private theorem eq_of_convex_le {c d y₁ y₂ m : ℝ≥0∞} (hc : 0 < c) (hd : 0 < d) (hcd : c + d = 1)
    (h1 : y₁ ≤ m) (h2 : y₂ ≤ m) (hm : m < ⊤) (h : m ≤ c * y₁ + d * y₂) : y₁ = m := by
  have hc1 : c ≤ 1 := hcd ▸ le_self_add
  have hd1 : d ≤ 1 := hcd ▸ le_add_self
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  have hdt : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hd1
  have hy1 : y₁ ≠ ⊤ := ne_top_of_le_ne_top hm.ne h1
  have hy2 : y₂ ≠ ⊤ := ne_top_of_le_ne_top hm.ne h2
  have hrhs : c * y₁ + d * y₂ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hct hy1, ENNReal.mul_ne_top hdt hy2⟩
  have hreal : m.toReal ≤ c.toReal * y₁.toReal + d.toReal * y₂.toReal := by
    have := ENNReal.toReal_mono hrhs h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top hct hy1) (ENNReal.mul_ne_top hdt hy2),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  have hcdr : c.toReal + d.toReal = 1 := by
    rw [← ENNReal.toReal_add hct hdt, hcd, ENNReal.toReal_one]
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
  have hdr : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hdt
  have h1r : y₁.toReal ≤ m.toReal := ENNReal.toReal_mono hm.ne h1
  have h2r : y₂.toReal ≤ m.toReal := ENNReal.toReal_mono hm.ne h2
  have hm' : c.toReal * m.toReal + d.toReal * m.toReal = m.toReal := by
    rw [← add_mul, hcdr, one_mul]
  have ha' : 0 ≤ c.toReal * (m.toReal - y₁.toReal) := mul_nonneg hcr.le (sub_nonneg.2 h1r)
  have hb' : 0 ≤ d.toReal * (m.toReal - y₂.toReal) := mul_nonneg hdr.le (sub_nonneg.2 h2r)
  have hzero : c.toReal * (m.toReal - y₁.toReal) = 0 := by nlinarith
  have heq : y₁.toReal = m.toReal := by
    rcases mul_eq_zero.1 hzero with h0 | h0
    · exact absurd h0 hcr.ne'
    · linarith
  exact (ENNReal.toReal_eq_toReal_iff' hy1 hm.ne).1 heq

open MathlibExt.Dynamics.Ergodic in
/-- Assume `δ > 0`. Given an `A`-invariant probability measure carried by `K δ` with positive
`aG s t`-entropy, there is an `A`-invariant, `A`-ergodic probability measure carried by `K δ` with
positive `aG s t`-entropy: the entropy maximizers on the compact set of invariant probability
measures carried by `K δ` form a compact face, which has an extreme point. -/
private theorem exists_ergodic_of_invariant {δ : ℝ} (hδ : 0 < δ) (μ : Measure X)
    [IsProbabilityMeasure μ] (hK : μ (K δ)ᶜ = 0)
    (hinv : ∀ s t : ℝ, MeasurePreserving (fun x : X ↦ aG s t • x) μ μ)
    {s t : ℝ} (hent : 0 < ksEntropy μ (fun x : X ↦ aG s t • x)) :
    ∃ ν : Measure X, ∃ _ : IsProbabilityMeasure ν, ν (K δ)ᶜ = 0 ∧
      (∀ s t : ℝ, MeasurePreserving (fun x : X ↦ aG s t • x) ν ν) ∧
      (∀ E : Set X, MeasurableSet E →
        (∀ s t : ℝ, (fun x : X ↦ aG s t • x) ⁻¹' E = E) → ν E = 0 ∨ ν Eᶜ = 0) ∧
      0 < ksEntropy ν (fun x : X ↦ aG s t • x) := by
  classical
  set T : X → X := fun x ↦ aG s t • x with hT
  set S : Set (ProbabilityMeasure X) := {ν | (ν : Measure X) ∈ invariantProbabilityMeasures
    diagFlow ∧ (ν : Measure X) (K δ) = 1} with hS
  have hScomp : IsCompact S :=
    isCompact_setOf_invariant_measure_eq_one (fun p ↦ continuous_const_smul _) (isCompact_K hδ)
  have hKm : MeasurableSet (K δ) := (isClosed_K δ).measurableSet
  have hμK : μ (K δ) = 1 := (prob_compl_eq_zero_iff hKm).1 hK
  set μP : ProbabilityMeasure X := ⟨μ, inferInstance⟩ with hμP
  have hμS : μP ∈ S := ⟨⟨fun p ↦ hinv p.1 p.2, inferInstance⟩, hμK⟩
  set H : ProbabilityMeasure X → ℝ≥0∞ := fun ν ↦ ksEntropy (ν : Measure X) T with hH
  obtain ⟨ν₀, hν₀S, hmax⟩ := (entropy_usc hδ s t).exists_isMaxOn ⟨μP, hμS⟩ hScomp
  set m := H ν₀ with hm
  have hmpos : 0 < m := lt_of_lt_of_le hent (hmax hμS)
  have hmtop : m < ⊤ := entropy_lt_top hδ s t (ν₀ : Measure X) hν₀S.1.1 hν₀S.2
  set M : Set (Measure X) := {ν ∈ invariantProbabilityMeasures diagFlow | ν (K δ) = 1} with hM
  set F : Set (Measure X) :=
    {ν | ν ∈ M ∧ ∃ h : IsProbabilityMeasure ν, H ⟨ν, h⟩ = m} with hF
  have hprob : ∀ ν ∈ F, IsProbabilityMeasure ν := fun ν h ↦ h.1.1.2
  have hFne : F.Nonempty := ⟨ν₀, ⟨hν₀S.1, hν₀S.2⟩, ν₀.2, rfl⟩
  have hFcomp : IsCompact {ν : ProbabilityMeasure X | (ν : Measure X) ∈ F} := by
    obtain ⟨v, hv, hveq⟩ := (upperSemicontinuousOn_iff_preimage_Ici.1 (entropy_usc hδ s t)) m
    have hset : {ν : ProbabilityMeasure X | (ν : Measure X) ∈ F} =
        S ∩ (fun ν : ProbabilityMeasure X ↦ ksEntropy (ν : Measure X) T) ⁻¹' Set.Ici m := by
      ext ν
      constructor
      · rintro ⟨h1, h, h2⟩
        exact ⟨h1, le_of_eq h2.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, ν.2, le_antisymm (hmax h1) h2⟩
    rw [hset, hveq]
    exact hScomp.inter_right hv
  have hface : IsExtreme ℝ≥0∞ M F := by
    refine ⟨fun ν h ↦ h.1, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ x hxF ⟨a, b, ha, hb, hab, hxeq⟩
    obtain ⟨-, hxp, hxm⟩ := hxF
    have hp1 := hx₁.1.2
    have hp2 := hx₂.1.2
    have hconv := ksEntropy_convex_le (T := T) (μ := x) (ν₁ := x₁) (ν₂ := x₂) (hx₁.1.1 (s, t))
      (hx₂.1.1 (s, t)) ha hb hab hxeq.symm
    have hle1 : ksEntropy x₁ T ≤ m := hmax (show (⟨x₁, hp1⟩ : ProbabilityMeasure X) ∈ S from hx₁)
    have hle2 : ksEntropy x₂ T ≤ m := hmax (show (⟨x₂, hp2⟩ : ProbabilityMeasure X) ∈ S from hx₂)
    have hxm' : ksEntropy x T = m := hxm
    rw [hxm'] at hconv
    exact ⟨hx₁, hp1, eq_of_convex_le ha hb hab hle1 hle2 hmtop hconv⟩
  obtain ⟨ν₁, hν₁ext, -⟩ := exists_mem_extremePoints_forall_integral_le hprob hFcomp hFne 0
  have hν₁M := hface.extremePoints_subset_extremePoints hν₁ext
  have hν₁e : IsExtremeInvariant diagFlow ν₁ :=
    (isExtreme_setOf_measure_eq_one diagFlow (K δ)).extremePoints_subset_extremePoints hν₁M
  obtain ⟨⟨hν₁inv, hν₁K⟩, hν₁p, hν₁m⟩ := hν₁ext.1
  refine ⟨ν₁, hν₁p, (prob_compl_eq_zero_iff hKm).2 hν₁K, fun s' t' ↦ hν₁inv.1 (s', t'), ?_, ?_⟩
  · intro E hE hEinv
    rcases hν₁e.measure_eq_zero_or_one hE (fun p ↦ hEinv p.1 p.2) with h | h
    · exact Or.inl h
    · exact Or.inr ((prob_compl_eq_zero_iff hE).2 h)
  · have h1 : ksEntropy ν₁ T = m := hν₁m
    rw [h1]
    exact hmpos

/-- For `δ > 0`, positive Hausdorff dimension of `boundedOrbitSet δ ∩ unitSquare` gives an
`A`-invariant, `A`-ergodic probability measure carried by `K δ` with positive `aG 1 2`-entropy. -/
private theorem exists_measure_of_dimH_pos {δ : ℝ} (hδ : 0 < δ)
    (hdim : 0 < dimH (boundedOrbitSet δ ∩ unitSquare)) :
    ∃ μ : Measure X, ∃ _ : IsProbabilityMeasure μ, μ (K δ)ᶜ = 0 ∧
      (∀ s t : ℝ, MeasurePreserving (fun x : X ↦ aG s t • x) μ μ) ∧
      (∀ E : Set X, MeasurableSet E →
        (∀ s t : ℝ, (fun x : X ↦ aG s t • x) ⁻¹' E = E) → μ E = 0 ∨ μ Eᶜ = 0) ∧
      0 < ksEntropy μ (fun x : X ↦ aG 1 2 • x) := by
  obtain ⟨κ, -, h0κ, hκF⟩ := ENNReal.lt_iff_exists_real_btwn.1 hdim
  have hκ : 0 < κ := ENNReal.ofReal_pos.1 h0κ
  obtain ⟨μ, hμ, hK, hinv, hent⟩ :=
    exists_invariant_measure_of_manyPoints hδ hκ (manyPoints_of_lt_dimH hκF)
  exact exists_ergodic_of_invariant hδ μ hK hinv hent

private theorem dimH_boundedOrbitSet_inter_eq_zero {δ : ℝ} (hδ : 0 < δ) :
    dimH (boundedOrbitSet δ ∩ unitSquare) = 0 := by
  by_contra h
  obtain ⟨μ, hμ, hK, hinv, herg, hent⟩ :=
    exists_measure_of_dimH_pos hδ (pos_iff_ne_zero.2 h)
  have hK1 : μ (K δ) = 1 := (prob_compl_eq_zero_iff (isClosed_K δ).measurableSet).1 hK
  refine false_of_entropy_pos hδ μ hinv herg (isCompact_Kcore hδ)
    (fun x hx ↦ by simpa [aG_zero_zero] using hx 0 0) (measure_Kcore_eq_one μ hinv hK1)
    (fun _ _ _ hx ↦ aG_smul_mem_Kcore hx) (fun k l hkl ↦ ?_) hent
  fin_cases k <;> fin_cases l <;> first | rfl | (exfalso; norm_num [ex] at hkl)

private theorem dimH_uniformSet_inter_eq_zero {c : ℝ} (hc : 0 < c) :
    dimH (uniformSet c ∩ unitSquare) = 0 := by
  have hδ : (0 : ℝ) < min 1 c := lt_min one_pos hc
  refine le_antisymm ?_ zero_le
  rw [← dimH_boundedOrbitSet_inter_eq_zero hδ]
  exact dimH_mono (inter_subset_inter_left _ (uniformSet_subset_boundedOrbitSet hc))

private theorem dimH_uniformSet_eq_zero {c : ℝ} (hc : 0 < c) : dimH (uniformSet c) = 0 := by
  refine le_antisymm ?_ zero_le
  calc dimH (uniformSet c)
      ≤ dimH (⋃ z : ℤ × ℤ,
          (fun p : ℝ × ℝ ↦ p + ((z.1 : ℝ), (z.2 : ℝ))) '' (uniformSet c ∩ unitSquare)) :=
        dimH_mono (uniformSet_subset_iUnion_translate c)
    _ = ⨆ z : ℤ × ℤ, dimH
          ((fun p : ℝ × ℝ ↦ p + ((z.1 : ℝ), (z.2 : ℝ))) '' (uniformSet c ∩ unitSquare)) :=
        dimH_iUnion _
    _ ≤ 0 := by
        refine iSup_le fun z ↦ ?_
        have h := (IsometryEquiv.addRight ((z.1 : ℝ), (z.2 : ℝ))).dimH_image
          (uniformSet c ∩ unitSquare)
        exact h.le.trans (dimH_uniformSet_inter_eq_zero hc).le

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstraussWanted

namespace Dynamics.EinsiedlerKatokLindenstrauss

open MetaMathlibExt (distToNearestInt)
open MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss
open MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

set_option linter.dupNamespace false in
/-- **Einsiedler–Katok–Lindenstrauss theorem.** For a real number $x$, write $\lVert x \rVert$
for the distance from $x$ to the nearest integer. The set of pairs $(\alpha, \beta)$ of real
numbers with $\liminf_{n \to \infty} n \cdot \lVert n\alpha \rVert \cdot \lVert n\beta \rVert > 0$,
the lower limit taken over natural numbers $n$, has Hausdorff dimension $0$ in $\mathbb{R}^2$.

Source: see manifest Via leanprover/lean-eval@38361be, problem `einsiedler_katok_lindenstrauss`. -/
theorem einsiedler_katok_lindenstrauss :
    dimH {(α, β) : ℝ × ℝ | Filter.atTop.liminf
      (fun n : ℕ ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) > 0} = 0 := by
  refine le_antisymm ?_ zero_le
  calc _ ≤ dimH (⋃ k : ℕ, uniformSet (1 / ((k : ℝ) + 1))) := dimH_mono subset_iUnion_uniformSet
    _ = ⨆ k : ℕ, dimH (uniformSet (1 / ((k : ℝ) + 1))) := dimH_iUnion _
    _ ≤ 0 := iSup_le fun k ↦ (dimH_uniformSet_eq_zero (by positivity)).le

end Dynamics.EinsiedlerKatokLindenstrauss

end MathlibExt.Dynamics.EinsiedlerKatokLindenstraussWanted
