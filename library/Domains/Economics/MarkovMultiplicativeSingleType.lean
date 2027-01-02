/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MarkovMultiplicativeProcessWithReset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The single-type stationary distribution and its moments

In the Markov multiplicative process with reset (`markovMultiplicativeProcessWithReset`) with one
type, the size has exactly one stationary distribution, and its real-power moments are
$\mathbb E[S^z] = (1 - \upsilon) / (1 - \upsilon \psi(z))$, where $\upsilon$ is the survival
probability and $\psi(z) = \mathbb E[G^z]$ is the moment of the gross growth rate.

## Main results

* `existsUnique_stationaryLaw_and_moment_eq`: the theorem.

## Implementation notes

The process is the kernel of `markovMultiplicativeProcessWithReset 1 d`, on sizes paired with the
only type, and the stationary distributions are the probability laws it fixes
(`IsStationaryLaw`). The moments are integrals in `[0, ∞]`, as is `moment`, and the quotient is
taken in `[0, ∞]`.

## References

* [B. K. Beare and A. A. Toda, *Determination of Pareto exponents in economic models driven by
  Markov multiplicative processes*][beare2022determination] (Section 4, Proposition 3 and
  Proposition 4 specialized to $N = 1$, where $A(z) = \upsilon \psi(z)$, $r = 1 - \upsilon$ and
  $\varpi = 1$) (not read; unverified)
-/

@[expose] public section

namespace Domains.Economics.MarkovMultiplicativeSingleType

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted

private noncomputable def growKernel (ν : Measure Positive) [SFinite ν] :
    Kernel Positive Positive where
  toFun s := ν.map fun g => grow g s
  measurable' := by
    have hgrow : Measurable fun p : Positive × Positive => grow p.1 p.2 :=
      ((measurable_subtype_coe.comp measurable_fst).mul
        (measurable_subtype_coe.comp measurable_snd)).subtype_mk
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h : (fun s : Positive => (ν.map fun g => grow g s) A) = fun s =>
        ν ((fun g => (g, s)) ⁻¹' ((fun p : Positive × Positive => grow p.1 p.2) ⁻¹' A)) := by
      funext s
      have hs : Measurable fun g : Positive => grow g s :=
        hgrow.comp (measurable_id.prodMk measurable_const)
      rw [Measure.map_apply hs hA]
      rfl
    rw [h]
    exact measurable_measure_prodMk_right (hgrow hA)

private lemma growKernel_apply (ν : Measure Positive) [SFinite ν] (s : Positive)
    {A : Set Positive} (hA : MeasurableSet A) : growKernel ν s A = ν {g | grow g s ∈ A} := by
  have hs : Measurable fun g : Positive => grow g s :=
    (measurable_subtype_coe.mul measurable_const).subtype_mk
  change (ν.map fun g => grow g s) A = _
  rw [Measure.map_apply hs hA]
  rfl

private noncomputable def T (ν : Measure Positive) [SFinite ν] (m : Measure Positive) :
    Measure Positive :=
  m.bind (growKernel ν)

private lemma T_apply (ν : Measure Positive) [SFinite ν] (m : Measure Positive)
    {A : Set Positive} (hA : MeasurableSet A) : T ν m A = ∫⁻ s, ν {g | grow g s ∈ A} ∂m := by
  rw [T, Measure.bind_apply hA (growKernel ν).aemeasurable]
  exact lintegral_congr fun s => growKernel_apply ν s hA

private lemma T_add (ν : Measure Positive) [SFinite ν] (m₁ m₂ : Measure Positive) :
    T ν (m₁ + m₂) = T ν m₁ + T ν m₂ := by
  ext A hA
  simp only [add_apply, T_apply ν _ hA, lintegral_add_measure]

private lemma T_smul (ν : Measure Positive) [SFinite ν] (c : ℝ≥0∞) (m : Measure Positive) :
    T ν (c • m) = c • T ν m := by
  ext A hA
  simp only [smul_apply, T_apply ν _ hA, lintegral_smul_measure, smul_eq_mul]

private lemma T_sum (ν : Measure Positive) [SFinite ν] (m : ℕ → Measure Positive) :
    T ν (Measure.sum m) = Measure.sum fun k => T ν (m k) := by
  ext A hA
  simp only [Measure.sum_apply _ hA, T_apply ν _ hA, lintegral_sum_measure]

private lemma T_univ (ν : Measure Positive) [IsProbabilityMeasure ν] (m : Measure Positive) :
    T ν m univ = m univ := by
  rw [T_apply ν m MeasurableSet.univ]
  simp

private lemma T_iter_add_smul (ν : Measure Positive) [SFinite ν] (n : ℕ) (a b : ℝ≥0∞)
    (m₁ m₂ : Measure Positive) :
    (T ν)^[n] (a • m₁ + b • m₂) = a • (T ν)^[n] m₁ + b • (T ν)^[n] m₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, T_add, T_smul, T_smul]

private lemma T_iter_univ (ν : Measure Positive) [IsProbabilityMeasure ν] (n : ℕ)
    (m : Measure Positive) : (T ν)^[n] m univ = m univ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', T_univ, ih]

private lemma lintegral_T (ν : Measure Positive) [SFinite ν] (m : Measure Positive)
    {f : Positive → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂(T ν m) = ∫⁻ s, ∫⁻ g, f (grow g s) ∂ν ∂m := by
  rw [T, Measure.lintegral_bind (growKernel ν).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun s => ?_
  change ∫⁻ x, f x ∂(ν.map fun g => grow g s) = _
  have hs : Measurable fun g : Positive => grow g s :=
    (measurable_subtype_coe.mul measurable_const).subtype_mk
  rw [lintegral_map hf hs]

private lemma lintegral_pw_T (ν : Measure Positive) [SFinite ν] (m : Measure Positive)
    (z : ℝ) :
    ∫⁻ s, ENNReal.ofReal (s.val ^ z) ∂(T ν m) =
      (∫⁻ g, ENNReal.ofReal (g.val ^ z) ∂ν) * ∫⁻ s, ENNReal.ofReal (s.val ^ z) ∂m := by
  have hpw : Measurable fun s : Positive => ENNReal.ofReal (s.val ^ z) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const z)
  rw [lintegral_T ν m hpw]
  simp_rw [show ∀ g s : Positive, ENNReal.ofReal ((grow g s).val ^ z) =
      ENNReal.ofReal (g.val ^ z) * ENNReal.ofReal (s.val ^ z) from fun g s => by
    change ENNReal.ofReal ((g.val * s.val) ^ z) = _
    rw [Real.mul_rpow g.2.le s.2.le, ENNReal.ofReal_mul (Real.rpow_nonneg g.2.le z)],
    lintegral_mul_const _ hpw]
  rw [lintegral_const_mul _ hpw]

private lemma lintegral_pw_iter (ν : Measure Positive) [SFinite ν] (z : ℝ) (k : ℕ) :
    ∫⁻ s, ENNReal.ofReal (s.val ^ z) ∂((T ν)^[k] (Measure.dirac resetSize)) =
      (∫⁻ g, ENNReal.ofReal (g.val ^ z) ∂ν) ^ k := by
  have hpw : Measurable fun s : Positive => ENNReal.ofReal (s.val ^ z) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const z)
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, lintegral_dirac' _ hpw, pow_zero]
    simp [resetSize]
  | succ k ih => rw [Function.iterate_succ_apply', lintegral_pw_T, ih, pow_succ, mul_comm]

/-- The candidate stationary size law: a geometric mixture of the laws of products of
growth factors. -/
private noncomputable def mstar (ν : Measure Positive) [SFinite ν] (υ : ℝ) : Measure Positive :=
  Measure.sum fun k =>
    (ENNReal.ofReal (1 - υ) * ENNReal.ofReal υ ^ k) • (T ν)^[k] (Measure.dirac resetSize)

private lemma mstar_apply (ν : Measure Positive) [SFinite ν] (υ : ℝ) {A : Set Positive}
    (hA : MeasurableSet A) :
    mstar ν υ A = ∑' k, ENNReal.ofReal (1 - υ) * ENNReal.ofReal υ ^ k *
      (T ν)^[k] (Measure.dirac resetSize) A := by
  simp only [mstar, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]

private lemma mstar_univ (ν : Measure Positive) [IsProbabilityMeasure ν] {υ : ℝ}
    (hυ0 : 0 ≤ υ) (hυ1 : υ < 1) : mstar ν υ univ = 1 := by
  rw [mstar_apply ν υ MeasurableSet.univ]
  simp_rw [T_iter_univ, measure_univ, mul_one]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hυ0, ENNReal.ofReal_one]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top

private lemma mstar_eq (ν : Measure Positive) [SFinite ν] (υ : ℝ) :
    mstar ν υ = ENNReal.ofReal υ • T ν (mstar ν υ) +
      ENNReal.ofReal (1 - υ) • Measure.dirac resetSize := by
  ext A hA
  rw [add_apply, smul_apply, smul_apply, mstar, T_sum,
    Measure.sum_apply _ hA, Measure.sum_apply _ hA, Measure.dirac_apply' _ hA]
  simp_rw [T_smul, smul_apply, smul_eq_mul, ← Function.iterate_succ_apply' (T ν)]
  rw [tsum_eq_zero_add' CompleteLattice.summable, add_comm, ← ENNReal.tsum_mul_left]
  congr 1
  · refine tsum_congr fun k => ?_
    rw [pow_succ]
    ring
  · simp [Measure.dirac_apply' _ hA]

private lemma eq_mstar (ν : Measure Positive) [IsProbabilityMeasure ν] {υ : ℝ}
    (hυ1 : υ < 1) (m : Measure Positive) (hm1 : m univ = 1)
    (hm : m = ENNReal.ofReal υ • T ν m + ENNReal.ofReal (1 - υ) • Measure.dirac resetSize) :
    m = mstar ν υ := by
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 - υ) * ENNReal.ofReal υ ^ k with hc
  have hiter : ∀ n : ℕ, m = (∑ k ∈ Finset.range n, c k • (T ν)^[k] (Measure.dirac resetSize)) +
      ENNReal.ofReal υ ^ n • (T ν)^[n] m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (T ν)^[n] m = ENNReal.ofReal υ • (T ν)^[n + 1] m +
          ENNReal.ofReal (1 - υ) • (T ν)^[n] (Measure.dirac resetSize) := by
        conv_lhs => rw [hm]
        rw [T_iter_add_smul, Function.iterate_succ_apply]
      conv_lhs => rw [ih, hstep]
      rw [Finset.sum_range_succ, smul_add, smul_smul, smul_smul, pow_succ, add_assoc,
        add_comm (_ • (T ν)^[n + 1] m), ← add_assoc, hc]
      simp only [mul_comm, add_assoc]
  ext A hA
  have hle : ∀ n, (T ν)^[n] m A ≤ 1 := fun n =>
    (measure_mono (subset_univ A)).trans (by rw [T_iter_univ, hm1])
  have hpart : ∀ n, m A = (∑ k ∈ Finset.range n, c k * (T ν)^[k] (Measure.dirac resetSize) A) +
      ENNReal.ofReal υ ^ n * (T ν)^[n] m A := by
    intro n
    conv_lhs => rw [hiter n]
    rw [add_apply, sum_apply, smul_apply, smul_eq_mul]
    simp only [smul_apply, smul_eq_mul]
  rw [mstar_apply ν υ hA]
  refine le_antisymm ?_ (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
  · have hlim : Tendsto (fun n : ℕ => (∑' k, c k * (T ν)^[k] (Measure.dirac resetSize) A) +
        ENNReal.ofReal υ ^ n) atTop (𝓝 ((∑' k, c k * (T ν)^[k] (Measure.dirac resetSize) A) + 0)) :=
      tendsto_const_nhds.add
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.2 hυ1))
    rw [add_zero] at hlim
    refine ge_of_tendsto' hlim fun n => ?_
    rw [hpart n]
    gcongr
    · exact sum_le_tsum _
    · calc ENNReal.ofReal υ ^ n * (T ν)^[n] m A ≤ ENNReal.ofReal υ ^ n * 1 := by gcongr; exact hle n
        _ = ENNReal.ofReal υ ^ n := mul_one _
  · rw [hpart n]
    exact le_self_add

/-- The size `s` with the only type. -/
private def emb (s : Positive) : State 1 := (s, 0)

private lemma measurable_emb : Measurable emb := measurable_id.prodMk measurable_const

private lemma emb_fst (x : State 1) : emb x.1 = x := Prod.ext rfl (Fin.fin_one_eq_zero x.2).symm

private lemma resetTypes_apply (d : ResetData 1) (B : Set (State 1)) :
    (d.resetTypes : Measure (Fin 1)) {k | (resetSize, k) ∈ B} =
      (emb ⁻¹' B).indicator 1 resetSize := by
  by_cases h : (resetSize, (0 : Fin 1)) ∈ B
  · have hset : {k : Fin 1 | (resetSize, k) ∈ B} = univ := by
      ext k
      simp [Fin.fin_one_eq_zero k, h]
    rw [hset, measure_univ, indicator_of_mem (show resetSize ∈ emb ⁻¹' B from h)]
    rfl
  · have hset : {k : Fin 1 | (resetSize, k) ∈ B} = ∅ := by
      ext k
      simp [Fin.fin_one_eq_zero k, h]
    rw [hset, measure_empty, indicator_of_notMem (show resetSize ∉ emb ⁻¹' B from h)]

private lemma kernel_apply (d : ResetData 1) {κ : Kernel (State 1) (State 1)}
    (hκ : IsResetKernel d κ) (s : Positive) {B : Set (State 1)} (hB : MeasurableSet B) :
    κ (emb s) B = ENNReal.ofReal (d.survival 0 0) *
        (d.growth 0 0 : Measure Positive) {g | grow g s ∈ emb ⁻¹' B} +
      ENNReal.ofReal (1 - d.survival 0 0) * (emb ⁻¹' B).indicator 1 resetSize := by
  rw [emb, hκ.2 s 0 B hB, Fin.sum_univ_one,
    show d.proposal 0 0 = 1 by
      simpa using (Matrix.mem_rowStochastic_iff_sum.1 d.proposal_stochastic).2 0,
    ENNReal.ofReal_one, one_mul,
    resetTypes_apply]
  rfl

/-- The size law of a stationary law satisfies the fixed-point equation of `mstar`. -/
private lemma marginal_eq (d : ResetData 1) {κ : Kernel (State 1) (State 1)}
    (hκ : IsResetKernel d κ) (μ : Measure (State 1)) [IsProbabilityMeasure μ]
    (hμ : μ.bind κ = μ) :
    μ.map Prod.fst = ENNReal.ofReal (d.survival 0 0) •
        T (d.growth 0 0 : Measure Positive) (μ.map Prod.fst) +
      ENNReal.ofReal (1 - d.survival 0 0) • Measure.dirac resetSize := by
  set ν : Measure Positive := (d.growth 0 0 : Measure Positive)
  ext A hA
  have hk : ∀ x : State 1, κ x (Prod.fst ⁻¹' A) = ENNReal.ofReal (d.survival 0 0) *
      ν {g | grow g x.1 ∈ A} + ENNReal.ofReal (1 - d.survival 0 0) * A.indicator 1 resetSize := by
    intro x
    conv_lhs => rw [← emb_fst x]
    rw [kernel_apply d hκ x.1 (measurable_fst hA)]
    rfl
  have hmeas : Measurable fun s : Positive => ν {g | grow g s ∈ A} := by
    have := (growKernel ν).measurable_coe hA
    simpa only [growKernel_apply ν _ hA] using this
  rw [Measure.map_apply measurable_fst hA]
  conv_lhs => rw [← hμ]
  rw [Measure.bind_apply (measurable_fst hA) κ.aemeasurable]
  simp_rw [hk]
  rw [lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (f := fun x : State 1 => ν {g | grow g x.1 ∈ A})
      (hmeas.comp measurable_fst),
    lintegral_const, measure_univ, mul_one, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, T_apply ν _ hA, lintegral_map hmeas measurable_fst,
    Measure.dirac_apply' _ hA]

/-- **The single-type stationary distribution and its moments.** In the Markov multiplicative
process with reset with one type, $N = 1$, write $S_t$ for the size at time $t$,
$\upsilon \in (0, 1)$ for the survival probability, $G$ for the gross growth rate and
$\psi(z) = \mathbb E[G^z]$, in $[0, \infty]$. Then:

1. $S_t$ has a unique stationary distribution: exactly one probability law of the size and type
   is stationary for the transition kernel;
2. for a stationary $S$ and real $z$,

    $$\mathbb E[S^z] = \frac{1 - \upsilon}{1 - \upsilon \psi(z)} \quad
    \text{if } \upsilon \psi(z) < 1.$$

Here $\mathbb E[S^z]$ is the integral of $s^z$ in $[0, \infty]$ against the stationary law, and the
quotient is taken in $[0, \infty]$.

The hypothesis $\upsilon \psi(z) < 1$ is the page's; the proof does not use it, since in
$[0, \infty]$ both sides are infinite when $\upsilon \psi(z) \ge 1$.

Source: as stated on the repository page *The single-type stationary distribution and its
moments* (`the-single-type-process-is-a-geometric-product.md` in the folder
`pareto-exponents-of-markov-multiplicative-processes` of
`graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution`), which credits
[B. K. Beare and A. A. Toda, *Determination of Pareto exponents in economic models driven by
Markov multiplicative processes*][beare2022determination] (Section 4, Proposition 3 and
Proposition 4 specialized to $N = 1$, where $A(z) = \upsilon \psi(z)$, $r = 1 - \upsilon$ and
$\varpi = 1$) (not read; unverified). -/
theorem existsUnique_stationaryLaw_and_moment_eq (d : ResetData 1)
    (hυ : d.survival 0 0 ∈ Set.Ioo 0 1) :
    let κ := (markovMultiplicativeProcessWithReset 1 d).1.kernel
    (∃! μ : ProbabilityMeasure (State 1), IsStationaryLaw κ μ) ∧
      ∀ μ : ProbabilityMeasure (State 1), IsStationaryLaw κ μ → ∀ z : ℝ,
        ENNReal.ofReal (d.survival 0 0) * moment d 0 0 z < 1 →
        ∫⁻ x, ENNReal.ofReal (x.1.val ^ z) ∂(μ : Measure (State 1)) =
          ENNReal.ofReal (1 - d.survival 0 0) /
            (1 - ENNReal.ofReal (d.survival 0 0) * moment d 0 0 z) := by
  intro κ
  have hκ : IsResetKernel d κ := (markovMultiplicativeProcessWithReset 1 d).2.1
  set υ := d.survival 0 0 with hυdef
  set ν : Measure Positive := (d.growth 0 0 : Measure Positive)
  have hυ0 : 0 ≤ υ := hυ.1.le
  have hυ1 : υ < 1 := hυ.2
  -- Every stationary law has the size law `mstar`, and is its image under `emb`.
  have hfst : ∀ μ : ProbabilityMeasure (State 1), IsStationaryLaw κ μ →
      (μ : Measure (State 1)).map Prod.fst = mstar ν υ := by
    intro μ hμ
    refine eq_mstar ν hυ1 _ ?_ (marginal_eq d hκ μ hμ)
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
  have hrec : ∀ μ : Measure (State 1), (μ.map Prod.fst).map emb = μ := by
    intro μ
    rw [Measure.map_map measurable_emb measurable_fst]
    have : emb ∘ Prod.fst = id := funext emb_fst
    rw [this, Measure.map_id]
  have : IsProbabilityMeasure (mstar ν υ) := ⟨mstar_univ ν hυ0 hυ1⟩
  refine ⟨⟨⟨(mstar ν υ).map emb, inferInstance⟩, ?_, ?_⟩,
    ?_⟩
  · -- The image of `mstar` is stationary.
    change ((mstar ν υ).map emb).bind κ = (mstar ν υ).map emb
    ext B hB
    have hmeas : Measurable fun s : Positive => ν {g | grow g s ∈ emb ⁻¹' B} := by
      have := (growKernel ν).measurable_coe (measurable_emb hB)
      simpa only [growKernel_apply ν _ (measurable_emb hB)] using this
    rw [Measure.bind_apply hB κ.aemeasurable, lintegral_map (κ.measurable_coe hB) measurable_emb,
      Measure.map_apply measurable_emb hB]
    simp_rw [kernel_apply d hκ _ hB]
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ (f := fun s : Positive => ν {g | grow g s ∈ emb ⁻¹' B}) hmeas,
      lintegral_const, measure_univ, mul_one]
    conv_rhs => rw [mstar_eq ν υ]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      T_apply ν _ (measurable_emb hB), Measure.dirac_apply' _ (measurable_emb hB)]
  · -- Uniqueness.
    intro μ hμ
    apply Subtype.ext
    change (μ : Measure (State 1)) = (mstar ν υ).map emb
    rw [← hfst μ hμ, hrec]
  · -- The moments.
    intro μ hμ z _hψ
    have hpw : Measurable fun s : Positive => ENNReal.ofReal (s.val ^ z) :=
      ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const z)
    rw [show (∫⁻ x, ENNReal.ofReal (x.1.val ^ z) ∂(μ : Measure (State 1))) =
        ∫⁻ s, ENNReal.ofReal (s.val ^ z) ∂((μ : Measure (State 1)).map Prod.fst) from
        (lintegral_map hpw measurable_fst).symm, hfst μ hμ, mstar,
      lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_pw_iter, smul_eq_mul, mul_assoc, ← mul_pow]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]
    rfl

end Domains.Economics.MarkovMultiplicativeSingleType
