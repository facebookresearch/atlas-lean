/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import MathlibExt.Probability.Distributions.LogNormal
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.GaussianLinearCombination

/-!
# Independent and autocorrelated log-normal clocks

`logNormal_relaxed_clocks` gives the independent branch law, finite-path transitions
and midpoint convention of the autocorrelated clock, sister contrasts and the common
rate–time scale ambiguity of the sequence likelihood.
-/

namespace Domains.Biology.Phylogenetics

open MeasureTheory ProbabilityTheory Filter Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open MathlibExt.Probability.Distributions.GaussianLinearCombination
open scoped NNReal Topology

private lemma logContrast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (h : IndepFun X Y P)
    (hx : HasLaw X (gaussianReal m v) P) (hy : HasLaw Y (gaussianReal m v) P) :
    variance (fun ω => X ω - Y ω) P = 2 * (v : ℝ) := by
  have hneg : IndepFun X (-Y) P := h.comp measurable_id measurable_neg
  have hl : HasLaw (X + -Y) (gaussianReal (m + -m) (v + v)) P :=
    ⟨hx.aemeasurable.add hy.aemeasurable.neg,
      gaussianReal_add_gaussianReal_of_indepFun hneg hx (gaussianReal_neg hy)⟩
  simp only [sub_eq_add_neg]
  rw [show (fun ω => X ω + -Y ω) = X + -Y from rfl, hl.variance_eq,
    variance_id_gaussianReal, NNReal.coe_add, two_mul]

private lemma rateMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} {w : ℝ≥0} (hr : 0 < r)
    (hl : HasLaw X (gaussianReal (Real.log r - w / 2) w) P) :
    HasLaw (fun ω => Real.exp (X ω)) (logNormalMeasure (Real.log r - w / 2) w) P ∧
    (∫ ω, Real.exp (X ω) ∂P) = r ∧ variance X P = w := by
  have he : HasLaw (fun ω => Real.exp (X ω)) (logNormalMeasure (Real.log r - w / 2) w) P :=
    HasLaw.comp (Y := Real.exp) ⟨Real.measurable_exp.aemeasurable, rfl⟩ hl
  refine ⟨he, ?_, ?_⟩
  · rw [he.integral_eq, integral_id_logNormalMeasure, sub_add_cancel, Real.exp_log hr]
  · rw [hl.variance_eq, variance_id_gaussianReal]

private lemma pathLaw {I : Type*} [Fintype I] (d : I → ℝ≥0) (v : ℝ≥0) (r : ℝ) (s : Finset I) :
    let w := v * ∑ i ∈ s, d i
    HasLaw (fun z : I → ℝ => Real.log r - w / 2 + ∑ i ∈ s, Real.sqrt (v * d i) * z i)
      (gaussianReal (Real.log r - w / 2) w) (Measure.pi fun _ : I => gaussianReal 0 1) := by
  let P := Measure.pi fun _ : I => gaussianReal 0 1
  have hZ : ∀ i : I, HasLaw (fun z : I → ℝ => z i) (gaussianReal 0 1) P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).map_eq⟩
  have h := hasLaw_finsetSum_mul_gaussianReal P _ hZ
    (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id)
    (fun i => Real.sqrt (v * d i)) s
  have hvar : (∑ i ∈ s, Real.sqrt (v * d i) ^ 2).toNNReal = v * ∑ i ∈ s, d i := by
    have hsq (i : I) : Real.sqrt (v * d i) ^ 2 = (v : ℝ) * d i :=
      Real.sq_sqrt (by positivity)
    simp_rw [hsq]
    rw [← Finset.mul_sum, ← NNReal.coe_sum, ← NNReal.coe_mul, Real.toNNReal_coe]
  rw [hvar] at h
  simpa only [zero_add] using gaussianReal_const_add h (Real.log r - ↑(v * ∑ i ∈ s, d i) / 2)

private lemma disjointPaths {I : Type*} [Fintype I] (a : I → ℝ) (s t : Finset I)
    (hs : Disjoint s t) (b c : ℝ) :
    IndepFun (fun z : I → ℝ => b + ∑ i ∈ s, a i * z i)
      (fun z => c + ∑ i ∈ t, a i * z i) (Measure.pi fun _ : I => gaussianReal 0 1) := by
  have hi : iIndepFun (fun i (z : I → ℝ) => z i) (Measure.pi fun _ : I => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h := hi.indepFun_finset s t hs measurable_pi_apply
  have h' := h.comp (show Measurable (fun z : s → ℝ => b + ∑ i : s, a i * z i) by fun_prop)
    (show Measurable (fun z : t → ℝ => c + ∑ i : t, a i * z i) by fun_prop)
  have hsum (u : Finset I) (z : I → ℝ) : (∑ i : u, a i * z i) = ∑ i ∈ u, a i * z i :=
    Finset.sum_coe_sort u (fun i => a i * z i)
  simpa only [Function.comp_def, hsum] using h'

/-- **Log-normal relaxed clocks.** Let `E` index the branches of a finite rooted time
tree. A branch from `u` to `w` has duration `Δ e` equal to the age of `u` minus that of
`w`. Durations may be zero. Let `μ > 0` be the mean rate and `v > 0` the dispersion.

* IR uses independent Gaussian log rates with mean `log μ - v / 2` and variance `v`.
  The rates are positive with mean `μ`. Two distinct branches have log contrast of
  variance `2v`, regardless of their durations.
* AR starts at `μ`. A path is the finite set of half-branches it traverses, with
  `false` first and `true` second. Given any starting rate `r > 0`, the rate after
  elapsed time `t` has log mean `log r - vt / 2`, log variance `vt` and mean `r`.
  These are finite observations of geometric Brownian motion: disjoint segments
  have independent innovations. The branch rate is sampled at the midpoint, not
  the child. Sister contrasts compare **endpoints** at equal time `t` from the split:
  conditional on the split rate, their log difference has variance `2vt`, tending
  to zero at zero. Conditioning here uses the transition law at each fixed `r`,
  with fresh independent Gaussian coordinates on the descendant segments.
* For either assignment of realised rates, the sequence likelihood depends on rates
  and times only through the substitution lengths `rate e * Δ e`. For any finite
  state space, generator `Q`, root weights `π`, alignment and assembly of the
  transition matrices into a pruning tree, dividing all rates by a positive factor
  and multiplying all ages by it preserves the likelihood. A nonunit factor changes
  each positive rate and duration. This is nonidentifiability before time calibration,
  not invariance of either prior. The algebraic equality needs no normalisation of
  `Q` or `π` and includes empty alignments and trees without branches.

The model conventions follow the ATLAS page *Independent and autocorrelated log-normal
rate models*. The moment, contrast and likelihood identities are derived here.

Source: [B. Rannala and Z. Yang, *Inferring speciation times under an episodic molecular
clock* (Theory, equations (2)–(9))][rannalaYang2007episodic] (not read; unverified).

Source: [M. dos Reis et al., *Using phylogenomic data to explore the effects of relaxed
clocks and calibration strategies on divergence time estimation: primates as a test case*
(Methods, Effect of Genome-Scale Data)][dosReis2018relaxedClocks] (not read; unverified). -/
public theorem logNormal_relaxed_clocks {E : Type*} [Fintype E]
    (Δ : E → ℝ≥0) (μ : ℝ) (v : ℝ≥0) (hμ : 0 < μ) (hv : 0 < v) :
    let G := gaussianReal (Real.log μ - v / 2) v
    let IR := Measure.pi fun _ : E => G
    let R := fun e (x : E → ℝ) => Real.exp (x e)
    let AR := Measure.pi fun _ : E × Bool => gaussianReal 0 1
    let d := fun i : E × Bool => Δ i.1 / 2
    let time := fun s : Finset (E × Bool) => ∑ i ∈ s, d i
    let A := fun (r : ℝ) (s : Finset (E × Bool)) (z : E × Bool → ℝ) =>
      Real.exp (Real.log r - ↑(v * time s) / 2 + ∑ i ∈ s, Real.sqrt (v * d i) * z i)
    let mid := fun r e => A r {(e, false)}
    iIndepFun R IR ∧
    (∀ e, (∀ x, 0 < R e x) ∧ HasLaw (Real.log ∘ R e) G IR ∧
      (∫ x, R e x ∂IR) = μ ∧ variance (Real.log ∘ R e) IR = v) ∧
    (∀ e f, e ≠ f → variance (fun x => Real.log (R e x) - Real.log (R f x)) IR = 2 * (v : ℝ)) ∧
    0 < 2 * (v : ℝ) ∧
    (∀ z, A μ ∅ z = μ) ∧
    (∀ r, 0 < r → ∀ s, (∀ z, 0 < A r s z) ∧
      HasLaw (Real.log ∘ A r s) (gaussianReal (Real.log r - ↑(v * time s) / 2) (v * time s)) AR ∧
      (∫ z, A r s z ∂AR) = r ∧
      variance (fun z => Real.log (A r s z) - Real.log r) AR = (v : ℝ) * time s) ∧
    (∀ r, 0 < r → ∀ e, HasLaw (mid r e)
      (logNormalMeasure (Real.log r - ↑(v * (Δ e / 2)) / 2) (v * (Δ e / 2))) AR) ∧
    (∀ r, 0 < r → ∀ s t (hst : Disjoint s t), IndepFun (A r s) (A r t) AR ∧
      (∀ z, A r (s.disjUnion t hst) z = A (A r s z) t z) ∧
      variance (fun z => Real.log (A r (s.disjUnion t hst) z) - Real.log (A r s z)) AR =
        (v : ℝ) * time t ∧
      (time s = time t → variance (fun z => Real.log (A r s z) - Real.log (A r t z)) AR =
        2 * (v : ℝ) * time s)) ∧
    Tendsto (fun t : ℝ≥0 => 2 * (v : ℝ) * t) (𝓝 0) (𝓝 0) ∧
    (∀ {S L : Type} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
      (tree : (E → Matrix S S ℝ) → Tree L S ℝ) (n : ℕ) (obs : Fin n → L → S)
      (rate : E → ℝ) (c : ℝ), 0 < c →
      let lik := fun M => ∏ j, likelihood (fun l => Pi.single (obs j l) 1) (tree M) π
      let M := fun e => ctmcTransition (rate e • Q) (Δ e)
      lik M = lik (fun e => ctmcTransition Q (rate e * Δ e)) ∧
      lik M = lik (fun e => ctmcTransition ((rate e / c) • Q) (c * Δ e)) ∧
      (c ≠ 1 → ∀ e, 0 < rate e → 0 < Δ e → rate e / c ≠ rate e ∧ c * (Δ e : ℝ) ≠ Δ e)) := by
  intro G IR R AR d time A mid
  have hi : iIndepFun (fun e (x : E → ℝ) => x e) IR :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hx : ∀ e, HasLaw (fun x : E → ℝ => x e) G IR := fun e =>
    ⟨(measurable_pi_apply e).aemeasurable, (measurePreserving_eval (fun _ : E => G) e).map_eq⟩
  refine ⟨hi.comp (fun _ => Real.exp) (fun _ => Real.measurable_exp), ?_, ?_,
    by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    simpa only [Function.comp_def, R, Real.log_exp] using
      And.intro (fun x : E → ℝ => Real.exp_pos (x e)) ⟨hx e, (rateMoments hμ (hx e)).2⟩
  · intro e f hef
    simpa only [R, Real.log_exp] using logContrast (hi.indepFun hef) (hx e) (hx f)
  · intro z
    simp [A, time, Real.exp_log hμ]
  · intro r hr s
    have h := pathLaw d v r s
    have hvar := (gaussianReal_sub_const h (Real.log r)).variance_eq
    rw [variance_id_gaussianReal, NNReal.coe_mul] at hvar
    refine ⟨fun _ => Real.exp_pos _, ?_, (rateMoments hr h).2.1, ?_⟩
    · simpa only [Function.comp_def, A, Real.log_exp] using h
    · simpa only [A, Real.log_exp, NNReal.coe_mul] using hvar
  · intro r hr e
    simpa only [mid, A, time, Finset.sum_singleton, d] using
      (rateMoments hr (pathLaw d v r {(e, false)})).1
  · intro r _hr s t hst
    have h := disjointPaths (fun i => Real.sqrt (v * d i)) s t hst
      (Real.log r - ↑(v * time s) / 2) (Real.log r - ↑(v * time t) / 2)
    have join (z) : A r (s.disjUnion t hst) z = A (A r s z) t z := by
      simp only [A, time, Finset.sum_disjUnion, Real.log_exp, NNReal.coe_mul, NNReal.coe_add]
      congr 1
      ring
    refine ⟨h.comp Real.measurable_exp Real.measurable_exp, join, ?_, ?_⟩
    · have diff : (fun z => Real.log (A r (s.disjUnion t hst) z) - Real.log (A r s z)) =
          (fun z => Real.log (A r t z) - Real.log r) := by
        funext z
        rw [join]
        simp only [A, Real.log_exp]
        ring
      rw [diff]
      have hvar := (gaussianReal_sub_const (pathLaw d v r t) (Real.log r)).variance_eq
      simpa only [A, Real.log_exp, variance_id_gaussianReal, NNReal.coe_mul] using hvar
    intro ht
    have ht' := pathLaw d v r t
    change HasLaw _ (gaussianReal (Real.log r - ↑(v * time t) / 2) (v * time t)) AR at ht'
    rw [← ht] at ht'
    simpa only [A, Real.log_exp, NNReal.coe_mul, mul_assoc] using
      logContrast h (pathLaw d v r s) ht'
  · simpa using (show Continuous (fun t : ℝ≥0 => 2 * (v : ℝ) * t) by fun_prop).tendsto 0
  · intro S L _ _ Q π tree n obs rate c hc lik M
    have hscale (e : E) : rate e / c * (c * Δ e) = rate e * Δ e := by field_simp
    refine ⟨by simp only [M, ctmcTransition_smul],
      by simp only [M, ctmcTransition_smul, hscale], ?_⟩
    intro hc1 e he hΔ
    have hΔ' : 0 < (Δ e : ℝ) := by exact_mod_cast hΔ
    constructor
    · intro h
      have eq := ((div_eq_iff hc.ne').mp h).symm.trans (mul_one _).symm
      exact hc1 (mul_left_cancel₀ he.ne' eq)
    · intro h
      exact hc1 (mul_right_cancel₀ hΔ'.ne' (h.trans (one_mul _).symm))

end Domains.Biology.Phylogenetics
