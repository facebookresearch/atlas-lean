/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import MathlibExt.InformationTheory.BinaryRelativeEntropy
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.DonskerVaradhanFormula
import MathlibExt.Probability.BernoulliSumPmf
import MathlibExt.Probability.PACBayes

/-!
# Seeger's PAC-Bayes-kl bound for binary losses

For a loss `ℓ θ z ∈ {0, 1}`, a prior `P` on `Θ` and an i.i.d. sample `S` of size `m ≥ 1` from
`D`, write `L_D θ = ∫ ℓ θ z dD` and `L_S θ = (1 / m) ∑ᵢ ℓ θ (S i)`, and let `kl` be the binary
relative entropy. For every `δ > 0`, outside an event of outer probability at most `δ`, every
posterior `Q` with `KL(Q ‖ P) < ∞` satisfies
`kl(E_Q L_S ‖ E_Q L_D) ≤ (KL(Q ‖ P) + log((m + 1) / δ)) / m`, and every `i` with `P {i} > 0`
satisfies `kl(L_S i ‖ L_D i) ≤ (log(1 / P {i}) + log((m + 1) / δ)) / m` (a negative bound is read
as `0`, which happens only for `δ > m + 1`). The source takes `0 < δ < 1` and does not state the
point-mass form; the range `δ ≥ 1` and the point-mass form are derived here. The posterior bound
is (26) in the proof of the source's Theorem 1 (Appendix A, p. 265); the theorem itself (p. 239)
states the one-sided bound (6), which follows from (26). The source's statement, with `δ < 1` and
with the point-mass form assuming `Θ` countable and every subset of `Θ` measurable, follows.

## Proof

* For each `θ`, the count `m L_S θ` is binomial with parameters `m` and `p = L_D θ`
  (`ProbabilityTheory.bernoulli_sum_pmf_iid`). By the type bound
  `ProbabilityTheory.ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy`, each of the
  `m + 1` terms of
  `E_S exp (m kl(L_S θ ‖ L_D θ)) = ∑_{j ≤ m} P(m L_S θ = j) exp (m kl(j / m ‖ p))` is at most
  one, so `E_S exp (m kl(L_S θ ‖ L_D θ)) ≤ m + 1`.
* Integrating against `P` and swapping the integrals, `G S = ∫ exp (m kl(L_S θ ‖ L_D θ)) dP`
  satisfies `E_S G ≤ m + 1`, and Markov's inequality bounds the event `(m + 1) / δ ≤ G S`
  by `δ`; only `0 < δ` is used.
* Off that event, take a Donsker–Varadhan test function on `Bool` with values `a` and `b`, and
  let `c = E_Q L_D e^a + (1 - E_Q L_D) e^b`. The bounded function
  `f = m (L_S a + (1 - L_S) b - log c - (L_D e^a + (1 - L_D) e^b) / c + 1)` has
  `∫ f dQ = m (E_Q L_S a + (1 - E_Q L_S) b - log c)`, and the tangent-line bound
  `log x ≤ log c + x / c - 1` with the Donsker–Varadhan inequality on `Bool` gives
  `f ≤ m kl(L_S ‖ L_D)` pointwise. The change of measure
  `∫ f dQ ≤ KL(Q ‖ P) + log ∫ exp f dP < KL(Q ‖ P) + log((m + 1) / δ)` and the variational
  formula `MathlibExt.InformationTheory.DonskerVaradhan.klDiv_eq_iSup` give the posterior
  bound. The tangent-line bound takes the place of a joint convexity argument for `kl`.
* For `i` with `P {i} > 0`, Markov's inequality at the level `exp (m kl(L_S i ‖ L_D i))`, whose
  superlevel set contains `i`, gives `exp (m kl(L_S i ‖ L_D i)) P {i} ≤ G S`; neither
  countability of `Θ` nor measurability of `{i}` is used.
* The source's statement follows from the general one by monotonicity of the outer measure.

## Main results

* `MathlibExt.Probability.PACBayes.seeger_pacBayes_kl_of_pos`: Seeger's PAC-Bayes-kl bound with
  its point-mass form, for every `δ > 0` and every hypothesis space.
* `MathlibExt.Probability.PACBayes.seeger_pacBayes_kl`: the source's statement, for `0 < δ < 1`,
  with the point-mass form for a countable hypothesis space whose subsets are all measurable.

## References

* [M. Seeger, *PAC-Bayesian Generalisation Error Bounds for Gaussian Process Classification*
  (Theorem 1, p. 239, and (26) in its proof, Appendix A, p. 265)][seeger2002pacbayes]
-/

open MeasureTheory ProbabilityTheory
open InformationTheory (klDiv)
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

open MathlibExt.InformationTheory CSLibExt.MachineLearning.GeneralizationBounds

/-- The projection of a real number onto the unit interval. -/
private noncomputable def toI (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

private lemma coe_toI {x : ℝ} (hx : x ∈ unitInterval) : (toI x : ℝ) = x := by
  simp [toI, Set.projIcc_of_mem _ hx]

private lemma measurable_toI : Measurable toI :=
  (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable

/-- The exponential `exp (m x)` of `m` times a divergence `x ∈ [0, ∞]`, with `0 · ∞ = 0`; for
`m ≠ 0` it is `∞` at `x = ∞`. -/
private noncomputable def expScale (m : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  EReal.exp (((m : ℝ≥0∞) * x : ℝ≥0∞) : EReal)

private lemma measurable_expScale (m : ℕ) : Measurable (expScale m) :=
  EReal.measurable_exp.comp (measurable_coe_ennreal_ereal.comp (measurable_id.const_mul _))

private lemma expScale_top {m : ℕ} (hm : m ≠ 0) : expScale m ⊤ = ⊤ := by
  rw [expScale, ENNReal.mul_top (Nat.cast_ne_zero.mpr hm), EReal.coe_ennreal_top, EReal.exp_top]

private lemma expScale_of_ne_top (m : ℕ) {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    expScale m x = ENNReal.ofReal (Real.exp (m * x.toReal)) := by
  have h : ((m : ℝ≥0∞) * x : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) * x.toReal) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hx]
  rw [expScale, h, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg), EReal.exp_coe]

/-- A binomial probability `C(m, j) p ^ j (1 - p) ^ (m - j)` times `exp (m kl(x ‖ p))`, where
`x = j / m`, is at most one; where the divergence is infinite, the probability is zero. -/
private lemma expScale_mul_ofReal_choose_le_one {m j : ℕ} (hm : 0 < m) (hj : j ≤ m)
    (p x : unitInterval) (hx : (x : ℝ) = j / m) :
    expScale m (binaryRelativeEntropy x p) *
      ENNReal.ofReal ((m.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m - j)) ≤ 1 := by
  have h := ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy hm hj p x hx
  rw [EReal.exp_neg] at h
  refine (mul_le_mul_right h _).trans ?_
  set a := expScale m (binaryRelativeEntropy x p)
  change a * a⁻¹ ≤ 1
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha]
  rcases eq_or_ne a ⊤ with ha' | ha'
  · simp [ha']
  · exact (ENNReal.mul_inv_cancel ha ha').le

/-- **Exponential moment of the binary relative entropy for one hypothesis.** For a loss with
values in `{0, 1}` and an i.i.d. sample of size `m`, `E_S exp (m kl(L_S θ ‖ L_D θ)) ≤ m + 1`. -/
private lemma lintegral_expScale_le {Θ Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (ℓ : Θ → Z → ℝ) (θ : Θ) (hℓθ : Measurable (ℓ θ))
    (hbinary : ∀ z, ℓ θ z = 0 ∨ ℓ θ z = 1) (m : ℕ) [NeZero m] :
    ∫⁻ S, expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ)) (toI (risk ℓ D θ)))
      ∂(Measure.pi fun _ : Fin m => D) ≤ m + 1 := by
  set μ := Measure.pi fun _ : Fin m => D
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set B : Set Z := {z | ℓ θ z = 1}
  have hB : MeasurableSet B := hℓθ (measurableSet_singleton 1)
  have hind : ∀ z, ((B.indicator (1 : Z → ℕ) z : ℕ) : ℝ) = ℓ θ z := by
    intro z
    rcases hbinary z with h | h <;> simp [B, h]
  have hindR : (fun z => ℓ θ z) = B.indicator (1 : Z → ℝ) := by
    funext z
    rcases hbinary z with h | h <;> simp [B, h]
  set p : ℝ := D.real B
  have hp01 : p ∈ unitInterval := by simp [p]
  have hrisk : risk ℓ D θ = p := by
    simp only [risk]
    rw [hindR]
    exact integral_indicator_one hB
  -- The indicators of a loss of one are i.i.d. Bernoulli with parameter `p`.
  set X : Fin m → (Fin m → Z) → ℕ := fun i S => B.indicator (1 : Z → ℕ) (S i)
  have hXmeas : ∀ i, Measurable (X i) := fun i =>
    (measurable_one.indicator hB).comp (measurable_pi_apply i)
  have hBern : ∀ i, IsBernoulliRV (X i) μ p := fun i =>
    ⟨hp01, (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) hB.nullMeasurableSet).fun_comp
      (measurePreserving_eval (fun _ : Fin m => D) i).hasLaw⟩
  have hIndep : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ : Fin m => B.indicator (1 : Z → ℕ)) fun _ =>
      (measurable_one.indicator hB).aemeasurable
  set N : (Fin m → Z) → ℕ := fun S => ∑ i, X i S
  have hN : Measurable N := Finset.measurable_sum _ fun i _ => hXmeas i
  have hNle : ∀ S, N S ≤ m := by
    intro S
    calc N S ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by
          simp only [X, Set.indicator_apply]
          split_ifs <;> simp
      _ = m := by simp
  have hemp : ∀ S, empiricalRisk ℓ S θ = (N S : ℝ) / m := by
    intro S
    simp only [empiricalRisk, N, Nat.cast_sum, X, hind]
    ring
  set w : Fin (m + 1) → ℝ≥0∞ := fun j =>
    expScale m (binaryRelativeEntropy (toI (((j : ℕ) : ℝ) / m)) (toI p))
  have hpt : ∀ S, expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ))
      (toI (risk ℓ D θ))) ≤ ∑ j : Fin (m + 1), (N ⁻¹' {(j : ℕ)}).indicator (fun _ => w j) S := by
    intro S
    let j₀ : Fin (m + 1) := ⟨N S, Nat.lt_succ_of_le (hNle S)⟩
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j₀))
    rw [Set.indicator_of_mem (show S ∈ N ⁻¹' {(j₀ : ℕ)} from rfl), hemp, hrisk]
  have hterm : ∀ j : Fin (m + 1), w j * μ (N ⁻¹' {(j : ℕ)}) ≤ 1 := by
    intro j
    have hj : (j : ℕ) ≤ m := j.is_le
    have hjm : ((j : ℕ) : ℝ) / m ∈ unitInterval :=
      ⟨by positivity, by rw [div_le_one hmR]; exact_mod_cast hj⟩
    have hmass : (μ (N ⁻¹' {(j : ℕ)})).toReal =
        (m.choose j : ℝ) * ((toI p : unitInterval) : ℝ) ^ (j : ℕ) *
          (1 - ((toI p : unitInterval) : ℝ)) ^ (m - j) := by
      rw [coe_toI hp01]
      exact bernoulli_sum_pmf_iid hBern hIndep hXmeas j
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hmass]
    exact expScale_mul_ofReal_choose_le_one hm hj (toI p) (toI (((j : ℕ) : ℝ) / m)) (coe_toI hjm)
  calc ∫⁻ S, expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ))
        (toI (risk ℓ D θ))) ∂μ
      ≤ ∫⁻ S, ∑ j : Fin (m + 1), (N ⁻¹' {(j : ℕ)}).indicator (fun _ => w j) S ∂μ :=
        lintegral_mono hpt
    _ = ∑ j : Fin (m + 1), w j * μ (N ⁻¹' {(j : ℕ)}) := by
        rw [lintegral_finsetSum _ fun j _ =>
          measurable_const.indicator (hN (measurableSet_singleton _))]
        exact Finset.sum_congr rfl fun j _ =>
          lintegral_indicator_const (hN (measurableSet_singleton _)) _
    _ ≤ ∑ _j : Fin (m + 1), (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => hterm j
    _ = m + 1 := by simp

private lemma mem_Icc_of_binary {Θ Z : Type*} {ℓ : Θ → Z → ℝ}
    (hbinary : ∀ θ z, ℓ θ z = 0 ∨ ℓ θ z = 1) (θ : Θ) (z : Z) : ℓ θ z ∈ Set.Icc 0 1 := by
  rcases hbinary θ z with h | h <;> simp [h]

private lemma empiricalRisk_mem_unitInterval {Θ Z : Type*} {ℓ : Θ → Z → ℝ}
    (hbinary : ∀ θ z, ℓ θ z = 0 ∨ ℓ θ z = 1) {m : ℕ} [NeZero m] (S : Fin m → Z) (θ : Θ) :
    empiricalRisk ℓ S θ ∈ unitInterval := by
  rw [empiricalRisk, one_div]
  exact empiricalRisk_mem_Icc (mem_Icc_of_binary hbinary) (Nat.pos_of_ne_zero (NeZero.ne m)) θ S

private lemma measurable_risk_of_uncurry {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {ℓ : Θ → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) : Measurable (risk ℓ D) :=
  (hℓ.stronglyMeasurable.integral_prod_right' (ν := D)).measurable

private lemma measurable_empiricalRisk_prod {Θ Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Z] {ℓ : Θ → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) (m : ℕ)
    [NeZero m] : Measurable fun x : (Fin m → Z) × Θ => empiricalRisk ℓ x.1 x.2 :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))

/-- Binary relative entropy along measurable maps into the unit interval is measurable, as a
lower semicontinuous function on the square. -/
private lemma measurable_binaryRelativeEntropy_comp {α : Type*} [MeasurableSpace α]
    {f g : α → unitInterval} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => binaryRelativeEntropy (f x) (g x) :=
  lowerSemicontinuous_binaryRelativeEntropy.measurable.comp (hf.prodMk hg)

private lemma measurable_expScale_binaryRelativeEntropy {Θ Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] (ℓ : Θ → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (m : ℕ) [NeZero m] :
    Measurable fun x : (Fin m → Z) × Θ => expScale m
      (binaryRelativeEntropy (toI (empiricalRisk ℓ x.1 x.2)) (toI (risk ℓ D x.2))) :=
  (measurable_expScale m).comp (measurable_binaryRelativeEntropy_comp
    (measurable_toI.comp (measurable_empiricalRisk_prod hℓ m))
    (measurable_toI.comp ((measurable_risk_of_uncurry D hℓ).comp measurable_snd)))

/-- Binary relative entropy is at most `B` when the Donsker–Varadhan gain of every test function
on `Bool`, with values `a` at `true` and `b` at `false`, is at most `B`. -/
private lemma binaryRelativeEntropy_le_ofReal_of_forall (q p : unitInterval) (B : ℝ)
    (h : ∀ a b : ℝ, (q : ℝ) * a + (1 - (q : ℝ)) * b -
      Real.log ((p : ℝ) * Real.exp a + (1 - (p : ℝ)) * Real.exp b) ≤ B) :
    binaryRelativeEntropy q p ≤ ENNReal.ofReal B := by
  unfold binaryRelativeEntropy
  rw [DonskerVaradhan.klDiv_eq_iSup]
  refine iSup₂_le fun f _ => ENNReal.ofReal_le_ofReal ?_
  simpa [integral_bernoulliMeasure] using h (f true) (f false)

/-- The Donsker–Varadhan lower bound for binary relative entropy, for the test function with
values `a` at `true` and `b` at `false`. -/
private lemma ofReal_le_binaryRelativeEntropy (q p : unitInterval) (a b : ℝ) :
    ENNReal.ofReal ((q : ℝ) * a + (1 - (q : ℝ)) * b -
      Real.log ((p : ℝ) * Real.exp a + (1 - (p : ℝ)) * Real.exp b)) ≤
      binaryRelativeEntropy q p := by
  have hC : ∀ x : Bool, |(if x then a else b)| ≤ |a| + |b| := by
    intro x
    cases x <;> simp
  have h := DonskerVaradhan.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := bernoulliMeasure true false q) (ν := bernoulliMeasure true false p)
    (Measurable.of_discrete (f := fun x : Bool => if x then a else b)) hC
  simpa [integral_bernoulliMeasure, binaryRelativeEntropy] using h

/-- On the event `∫ exp (m kl(L_S ‖ L_D)) dP < E`, every posterior `Q` with finite divergence
satisfies `kl(E_Q L_S ‖ E_Q L_D) ≤ (KL(Q ‖ P) + log E) / m`. -/
private lemma posteriorBound_of_lintegral_lt {Θ Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Z] (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z)
    [IsProbabilityMeasure D] (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hbinary : ∀ θ z, ℓ θ z = 0 ∨ ℓ θ z = 1) (m : ℕ) [NeZero m] (S : Fin m → Z) {E : ℝ}
    (hE : 0 < E)
    (hG : ∫⁻ θ, expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ))
      (toI (risk ℓ D θ))) ∂P < ENNReal.ofReal E)
    (Q : Measure Θ) [IsProbabilityMeasure Q] (hKL : klDiv Q P ≠ ⊤) :
    ∃ q p : unitInterval, (q : ℝ) = ∫ θ, empiricalRisk ℓ S θ ∂Q ∧
      (p : ℝ) = ∫ θ, risk ℓ D θ ∂Q ∧
      binaryRelativeEntropy q p ≤ ENNReal.ofReal (((klDiv Q P).toReal + Real.log E) / m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : Measurable fun θ => empiricalRisk ℓ S θ :=
    (measurable_empiricalRisk_prod hℓ m).comp (measurable_const.prodMk measurable_id)
  have hR : Measurable (risk ℓ D) := measurable_risk_of_uncurry D hℓ
  have hr01 : ∀ θ, empiricalRisk ℓ S θ ∈ unitInterval := empiricalRisk_mem_unitInterval hbinary S
  have hR01 : ∀ θ, risk ℓ D θ ∈ unitInterval := fun θ =>
    risk_mem_Icc D hℓ (mem_Icc_of_binary hbinary) θ
  have hrb : ∀ θ, |empiricalRisk ℓ S θ| ≤ 1 := fun θ =>
    abs_le.2 ⟨by linarith [(hr01 θ).1], (hr01 θ).2⟩
  have hRb : ∀ θ, |risk ℓ D θ| ≤ 1 := fun θ => abs_le.2 ⟨by linarith [(hR01 θ).1], (hR01 θ).2⟩
  have hri : Integrable (fun θ => empiricalRisk ℓ S θ) Q :=
    (DonskerVaradhan.integrable_of_bounded hr hrb).1
  have hRi : Integrable (risk ℓ D) Q := (DonskerVaradhan.integrable_of_bounded hR hRb).1
  have hq01 : ∫ θ, empiricalRisk ℓ S θ ∂Q ∈ unitInterval :=
    ⟨integral_nonneg fun θ => (hr01 θ).1,
      (integral_mono hri (integrable_const 1) fun θ => (hr01 θ).2).trans (by simp)⟩
  have hp01 : ∫ θ, risk ℓ D θ ∂Q ∈ unitInterval :=
    ⟨integral_nonneg fun θ => (hR01 θ).1,
      (integral_mono hRi (integrable_const 1) fun θ => (hR01 θ).2).trans (by simp)⟩
  refine ⟨⟨_, hq01⟩, ⟨_, hp01⟩, rfl, rfl, ?_⟩
  refine binaryRelativeEntropy_le_ofReal_of_forall _ _ _ fun a b => ?_
  dsimp only
  set qQ := ∫ θ, empiricalRisk ℓ S θ ∂Q
  set pQ := ∫ θ, risk ℓ D θ ∂Q
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < t * Real.exp a + (1 - t) * Real.exp b := by
    intro t ht0 ht1
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]
      simp [Real.exp_pos]
    · have := Real.exp_pos a
      have := Real.exp_pos b
      nlinarith
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = pQ * Real.exp a + (1 - pQ) * Real.exp b := ⟨_, rfl⟩
  have hc : 0 < c := hc_def ▸ hpos _ hp01.1 hp01.2
  -- The affine test function `f = α L_S + β L_D + γ` on `Θ`.
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (m : ℝ) * (a - b) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -((m : ℝ) * (Real.exp a - Real.exp b) / c) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (m : ℝ) * (b - Real.log c - Real.exp b / c + 1) := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : Θ → ℝ,
      f = fun θ => α * empiricalRisk ℓ S θ + β * risk ℓ D θ + γ := ⟨_, rfl⟩
  have hf : Measurable f := hf_def ▸
    ((measurable_const.mul hr).add (measurable_const.mul hR)).add measurable_const
  have hfθ : ∀ θ, f θ = α * empiricalRisk ℓ S θ + β * risk ℓ D θ + γ := fun θ => by
    rw [hf_def]
  have hfb : ∀ θ, |f θ| ≤ |α| + |β| + |γ| := by
    intro θ
    have h1 := mul_le_of_le_one_right (abs_nonneg α) (hrb θ)
    have h2 := mul_le_of_le_one_right (abs_nonneg β) (hRb θ)
    calc |f θ| ≤ |α * empiricalRisk ℓ S θ| + |β * risk ℓ D θ| + |γ| := by
          rw [hfθ]
          exact abs_add_three _ _ _
      _ = |α| * |empiricalRisk ℓ S θ| + |β| * |risk ℓ D θ| + |γ| := by
          rw [abs_mul α, abs_mul β]
      _ ≤ |α| + |β| + |γ| := by linarith
  have hDV := DonskerVaradhan.integral_sub_log_integral_exp_le_toReal_klDiv hKL hf hfb
  have hcc : (Real.exp a - Real.exp b) * pQ + Real.exp b = c := by
    rw [hc_def]
    ring
  have hfQ : ∫ θ, f θ ∂Q = m * (qQ * a + (1 - qQ) * b - Real.log c) := by
    have hint1 : Integrable (fun θ => α * empiricalRisk ℓ S θ) Q := hri.const_mul α
    have hint2 : Integrable (fun θ => β * risk ℓ D θ) Q := hRi.const_mul β
    have hint12 : Integrable (fun θ => α * empiricalRisk ℓ S θ + β * risk ℓ D θ) Q :=
      hint1.add hint2
    calc ∫ θ, f θ ∂Q = ∫ θ, (α * empiricalRisk ℓ S θ + β * risk ℓ D θ + γ) ∂Q := by
          simp only [hfθ]
      _ = α * qQ + β * pQ + γ := by
          rw [integral_add hint12 (integrable_const γ), integral_add hint1 hint2,
            integral_const_mul, integral_const_mul]
          simp [qQ, pQ]
      _ = m * (qQ * a + (1 - qQ) * b - Real.log c) +
            m * (1 - ((Real.exp a - Real.exp b) * pQ + Real.exp b) / c) := by
          rw [hα, hβ, hγ]
          ring
      _ = m * (qQ * a + (1 - qQ) * b - Real.log c) := by
          rw [hcc, div_self hc.ne', sub_self, mul_zero, add_zero]
  have hexpi := (DonskerVaradhan.integrable_of_bounded (μ := P) hf hfb).2
  have hZpos : 0 < ∫ θ, Real.exp (f θ) ∂P := integral_exp_pos hexpi
  -- Pointwise, `f θ ≤ m kl(L_S θ ‖ L_D θ)`, by the tangent line of `log` at `c`.
  have hpt : ∀ θ, ENNReal.ofReal (Real.exp (f θ)) ≤
      expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ)) (toI (risk ℓ D θ))) := by
    intro θ
    obtain ⟨x, hx_def⟩ : ∃ x : ℝ,
        x = risk ℓ D θ * Real.exp a + (1 - risk ℓ D θ) * Real.exp b := ⟨_, rfl⟩
    have hx : 0 < x := hx_def ▸ hpos _ (hR01 θ).1 (hR01 θ).2
    have htan : Real.log x - Real.log c ≤ x / c - 1 := by
      rw [← Real.log_div hx.ne' hc.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx hc)
    have hfx : f θ = m * (empiricalRisk ℓ S θ * a + (1 - empiricalRisk ℓ S θ) * b -
        Real.log c - x / c + 1) := by
      rw [hfθ, hα, hβ, hγ, hx_def]
      ring
    have hfle : f θ ≤ m * (empiricalRisk ℓ S θ * a + (1 - empiricalRisk ℓ S θ) * b -
        Real.log x) := by
      rw [hfx]
      exact mul_le_mul_of_nonneg_left (by linarith) hmR.le
    have hbool := ofReal_le_binaryRelativeEntropy (toI (empiricalRisk ℓ S θ))
      (toI (risk ℓ D θ)) a b
    rw [coe_toI (hr01 θ), coe_toI (hR01 θ), ← hx_def] at hbool
    by_cases htop : binaryRelativeEntropy (toI (empiricalRisk ℓ S θ)) (toI (risk ℓ D θ)) = ⊤
    · rw [htop, expScale_top (NeZero.ne m)]
      exact le_top
    · rw [expScale_of_ne_top m htop]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hfle.trans ?_))
      exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal htop).1 hbool) hmR.le
  have hlt : ∫ θ, Real.exp (f θ) ∂P < E := by
    have h1 : ENNReal.ofReal (∫ θ, Real.exp (f θ) ∂P) < ENNReal.ofReal E := by
      rw [ofReal_integral_eq_lintegral_ofReal hexpi (ae_of_all _ fun θ => (Real.exp_pos _).le)]
      exact lt_of_le_of_lt (lintegral_mono hpt) hG
    exact (ENNReal.ofReal_lt_ofReal_iff hE).1 h1
  have hlog : Real.log (∫ θ, Real.exp (f θ) ∂P) < Real.log E := Real.log_lt_log hZpos hlt
  have key : (m : ℝ) * (qQ * a + (1 - qQ) * b - Real.log c) ≤
      (klDiv Q P).toReal + Real.log E := by
    rw [← hfQ]
    linarith
  rw [le_div_iff₀' hmR, ← hc_def]
  exact key

/-- On the event `∫ exp (m kl(L_S ‖ L_D)) dP < E`, every `i` with `P {i} > 0` satisfies
`kl(L_S i ‖ L_D i) ≤ (log (1 / P {i}) + log E) / m`; `P {i}` is an outer measure when `{i}` is
not measurable. -/
private lemma pointMassBound_of_lintegral_lt {Θ Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Z] (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z)
    [IsProbabilityMeasure D] (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hbinary : ∀ θ z, ℓ θ z = 0 ∨ ℓ θ z = 1) (m : ℕ) [NeZero m] (S : Fin m → Z) {E : ℝ}
    (hE : 0 < E)
    (hG : ∫⁻ θ, expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ))
      (toI (risk ℓ D θ))) ∂P < ENNReal.ofReal E)
    (i : Θ) (hi : 0 < P {i}) :
    ∃ q p : unitInterval, (q : ℝ) = empiricalRisk ℓ S i ∧ (p : ℝ) = risk ℓ D i ∧
      binaryRelativeEntropy q p ≤
        ENNReal.ofReal ((Real.log (1 / (P {i}).toReal) + Real.log E) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  refine ⟨toI (empiricalRisk ℓ S i), toI (risk ℓ D i),
    coe_toI (empiricalRisk_mem_unitInterval hbinary S i),
    coe_toI (risk_mem_Icc D hℓ (mem_Icc_of_binary hbinary) i), ?_⟩
  -- The integrand at the sample `S`, as a function of the hypothesis.
  have hF := (measurable_expScale_binaryRelativeEntropy D ℓ hℓ m).comp
    (measurable_prodMk_left (x := S))
  -- Markov's inequality at the level of the integrand at `i`, whose superlevel set contains `i`.
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hF.aemeasurable
    (expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S i)) (toI (risk ℓ D i))))
  have hsing : ({i} : Set Θ) ⊆ {θ | expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S i))
      (toI (risk ℓ D i))) ≤ expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ))
        (toI (risk ℓ D θ)))} :=
    Set.singleton_subset_iff.2 (Set.mem_ofPred.2 le_rfl)
  have h1 : expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S i)) (toI (risk ℓ D i))) *
      P {i} < ENNReal.ofReal E :=
    ((mul_le_mul_right (measure_mono hsing) _).trans hmarkov).trans_lt hG
  set k := binaryRelativeEntropy (toI (empiricalRisk ℓ S i)) (toI (risk ℓ D i))
  have hPi : P {i} ≠ ⊤ := measure_ne_top _ _
  have hPr : 0 < (P {i}).toReal := ENNReal.toReal_pos hi.ne' hPi
  have hk : k ≠ ⊤ := by
    intro hk
    rw [hk, expScale_top (NeZero.ne m), ENNReal.top_mul hi.ne'] at h1
    exact not_top_lt h1
  have h2 : Real.exp (m * k.toReal) * (P {i}).toReal < E := by
    rw [expScale_of_ne_top m hk, ← ENNReal.ofReal_toReal hPi,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff hE).1 h1
  have h3 : (m : ℝ) * k.toReal < Real.log (1 / (P {i}).toReal) + Real.log E := by
    have := Real.log_lt_log (mul_pos (Real.exp_pos _) hPr) h2
    rw [Real.log_mul (Real.exp_pos _).ne' hPr.ne', Real.log_exp] at this
    rw [one_div, Real.log_inv]
    linarith
  rw [← ENNReal.ofReal_toReal hk]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀' hmR]
  exact h3.le

/-- **Seeger's PAC-Bayes-kl bound for binary losses, general form.** Let $P$ be a probability
measure, the prior, on a measurable space $\Theta$ of hypotheses, let $D$ be a probability measure
on a measurable space of examples, and let the loss $\ell(\theta, z)$ take only the values $0$ and
$1$ and be jointly measurable in the hypothesis $\theta$ and the example $z$. For $m \ge 1$ and a
sample $S = (S_1, \dots, S_m)$ drawn from the product measure $D^m$, write
$L_D(\theta) = \int \ell(\theta, z) \, dD(z)$ for the risk and
$L_S(\theta) = \frac{1}{m} \sum_{j=1}^{m} \ell(\theta, S_j)$ for the empirical risk. For
$q, p \in [0, 1]$, let $\mathrm{kl}(q \,\|\, p) \in [0, \infty]$ be the relative entropy, in nats,
of the Bernoulli law with success probability $q$ with respect to the Bernoulli law with success
probability $p$, and for a probability measure $Q$ on $\Theta$ let
$\mathrm{KL}(Q \,\|\, P) \in [0, \infty]$ be the relative entropy of $Q$ with respect to $P$.

Then for every $\delta > 0$, the samples $S$ for which one of the following two bounds fails form
a set of outer probability at most $\delta$ under $D^m$. First, every probability measure $Q$ on
$\Theta$ with $\mathrm{KL}(Q \,\|\, P) < \infty$ satisfies

$$\mathrm{kl}\Big(\int L_S \, dQ \,\Big\|\, \int L_D \, dQ\Big) \le
\frac{\mathrm{KL}(Q \,\|\, P) + \log\frac{m + 1}{\delta}}{m}.$$

Second, every hypothesis $i$ with $P(\{i\}) > 0$ satisfies

$$\mathrm{kl}\big(L_S(i) \,\big\|\, L_D(i)\big) \le
\frac{\log\frac{1}{P(\{i\})} + \log\frac{m + 1}{\delta}}{m}.$$

Both averages over $Q$ lie in $[0, 1]$. A negative right-hand side is read as $0$, which happens
only when $\delta > m + 1$. When $\{i\}$ is not measurable, $P(\{i\})$ is its outer measure. The
bounds hold for all $Q$ and $i$ at once, so $Q$ may be chosen after seeing the sample, and the
outer probability needs no measurability of the set of samples where a bound fails.

The source proves the first bound, as (26), for the zero-one loss of a binary classifier and for
$\delta \in (0, 1)$, on every sample outside the event of (21) (Appendix A, pp. 264–265; $\delta$
is chosen on p. 239), and its argument applies to every loss with values $0$ and $1$. The bound
for every $\delta > 0$ is derived here, and so is the second bound, which the source does not
state.

Source: [M. Seeger, *PAC-Bayesian Generalisation Error Bounds for Gaussian Process
Classification* (Theorem 1, p. 239, and (26) in its proof, Appendix A,
p. 265)][seeger2002pacbayes]. -/
public theorem seeger_pacBayes_kl_of_pos {Θ Z : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z]
    (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z) [IsProbabilityMeasure D]
    (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hbinary : ∀ θ z, ℓ θ z = 0 ∨ ℓ θ z = 1)
    (m : ℕ) [NeZero m] (δ : ℝ) (hδ₀ : 0 < δ) :
    let L_D := CSLibExt.MachineLearning.GeneralizationBounds.risk ℓ D
    let L_S := fun S : Fin m → Z => CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk ℓ S
    let posteriorBound := fun S : Fin m → Z =>
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        ∃ q p : unitInterval,
          (q : ℝ) = ∫ θ, L_S S θ ∂Q ∧ (p : ℝ) = ∫ θ, L_D θ ∂Q ∧
          MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
            ENNReal.ofReal (((klDiv Q P).toReal + Real.log (((m : ℝ) + 1) / δ)) / m)
    let pointMassBound := fun S : Fin m → Z =>
      ∀ i : Θ, 0 < P {i} → ∃ q p : unitInterval,
        (q : ℝ) = L_S S i ∧ (p : ℝ) = L_D i ∧
        MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
          ENNReal.ofReal ((Real.log (1 / (P {i}).toReal) +
            Real.log (((m : ℝ) + 1) / δ)) / m)
    (Measure.pi fun _ : Fin m => D)
      {S | ¬ (posteriorBound S ∧ pointMassBound S)} ≤ ENNReal.ofReal δ := by
  intro L_D L_S posteriorBound pointMassBound
  have hE : (0 : ℝ) < ((m : ℝ) + 1) / δ := div_pos (by positivity) hδ₀
  set μ := Measure.pi fun _ : Fin m => D
  have hmeas := measurable_expScale_binaryRelativeEntropy D ℓ hℓ m
  set G : (Fin m → Z) → ℝ≥0∞ := fun S => ∫⁻ θ, expScale m (binaryRelativeEntropy
    (toI (empiricalRisk ℓ S θ)) (toI (risk ℓ D θ))) ∂P with hG_def
  have hG : Measurable G := hmeas.lintegral_prod_right'
  have hℓθ : ∀ θ, Measurable (ℓ θ) := fun θ => hℓ.comp (measurable_const.prodMk measurable_id)
  have hGint : ∫⁻ S, G S ∂μ ≤ m + 1 := by
    rw [hG_def, lintegral_lintegral_swap hmeas.aemeasurable]
    calc ∫⁻ θ, ∫⁻ S, expScale m (binaryRelativeEntropy (toI (empiricalRisk ℓ S θ))
          (toI (risk ℓ D θ))) ∂μ ∂P ≤ ∫⁻ _θ, ((m : ℝ≥0∞) + 1) ∂P :=
          lintegral_mono fun θ => lintegral_expScale_le D ℓ θ (hℓθ θ) (hbinary θ) m
      _ = m + 1 := by simp
  set ε := ENNReal.ofReal (((m : ℝ) + 1) / δ) with hε_def
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.2 hE).ne'
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Off the event `ε ≤ G S`, both bounds hold.
  have hsub : {S | ¬ (posteriorBound S ∧ pointMassBound S)} ⊆ {S | ε ≤ G S} := by
    intro S hS
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    exact hS ⟨fun Q hQ hKL => posteriorBound_of_lintegral_lt P D ℓ hℓ hbinary m S hE hlt Q hKL,
      fun i hi => pointMassBound_of_lintegral_lt P D ℓ hℓ hbinary m S hE hlt i hi⟩
  calc μ {S | ¬ (posteriorBound S ∧ pointMassBound S)} ≤ μ {S | ε ≤ G S} := measure_mono hsub
    _ ≤ (∫⁻ S, G S ∂μ) / ε := meas_ge_le_lintegral_div hG.aemeasurable hε0 hεtop
    _ ≤ ((m : ℝ≥0∞) + 1) / ε := by gcongr
    _ = ENNReal.ofReal δ := by
      rw [hε_def, show ((m : ℝ≥0∞) + 1) = ENNReal.ofReal ((m : ℝ) + 1) by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one],
        ← ENNReal.ofReal_div_of_pos hE]
      congr 1
      field_simp

/-- **Seeger's PAC-Bayes-kl bound for binary losses.** For a jointly measurable loss with
values in `{0, 1}`, a prior `P` fixed before an i.i.d. sample of size `m ≥ 1`, and
`0 < δ < 1`, outside a set of outer probability at most `δ`, simultaneously every posterior
probability measure `Q` with finite `KL(Q ‖ P)` satisfies
`kl(E_Q L_S ‖ E_Q L_D) ≤ (KL(Q ‖ P) + log((m + 1) / δ)) / m`.
Here `L_D θ = ∫ ℓ θ z dD` and `L_S θ = (1 / m) ∑ᵢ ℓ θ (S i)`.

On the same event, if the hypothesis space is countable and every subset is measurable,
every `i` with `P {i} > 0` satisfies
`kl(L_S i ‖ L_D i) ≤ (log(1 / P {i}) + log((m + 1) / δ)) / m`.
This point-mass form is derived here; the source does not state it. Countability of the
hypothesis space and measurability of its subsets are kept but not needed.
Binary relative entropy is KL between Bernoulli measures on `Bool`, in nats, retaining
infinite endpoint values. The unit-interval parameters are tied to the risks by equalities.
The outer-measure formulation requires no measurability assumption on the event quantified
over all posteriors, and permits posteriors chosen from the sample. The source's hypothesis
$\delta < 1$ is kept but not needed either: the general form of this bound, derived here, holds
for every $\delta > 0$, without these conditions on the hypothesis space.

Source: [M. Seeger, *PAC-Bayesian Generalisation Error Bounds for Gaussian Process
Classification* (Theorem 1, p. 239, and (26) in its proof, Appendix A,
p. 265)][seeger2002pacbayes].
The change-of-measure prerequisite is
`MathlibExt.InformationTheory.DonskerVaradhan.klDiv_eq_iSup`. -/
public theorem seeger_pacBayes_kl {Θ Z : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z]
    (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z) [IsProbabilityMeasure D]
    (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hbinary : ∀ θ z, ℓ θ z = 0 ∨ ℓ θ z = 1)
    (m : ℕ) [NeZero m] (δ : ℝ) (hδ₀ : 0 < δ) (_hδ₁ : δ < 1) :
    let L_D := CSLibExt.MachineLearning.GeneralizationBounds.risk ℓ D
    let L_S := fun S : Fin m → Z => CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk ℓ S
    let posteriorBound := fun S : Fin m → Z =>
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        ∃ q p : unitInterval,
          (q : ℝ) = ∫ θ, L_S S θ ∂Q ∧ (p : ℝ) = ∫ θ, L_D θ ∂Q ∧
          MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
            ENNReal.ofReal (((klDiv Q P).toReal + Real.log (((m : ℝ) + 1) / δ)) / m)
    let pointMassBound := fun S : Fin m → Z =>
      Countable Θ → (∀ A : Set Θ, MeasurableSet A) →
        ∀ i : Θ, 0 < P {i} → ∃ q p : unitInterval,
          (q : ℝ) = L_S S i ∧ (p : ℝ) = L_D i ∧
          MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
            ENNReal.ofReal ((Real.log (1 / (P {i}).toReal) +
              Real.log (((m : ℝ) + 1) / δ)) / m)
    (Measure.pi fun _ : Fin m => D)
      {S | ¬ (posteriorBound S ∧ pointMassBound S)} ≤ ENNReal.ofReal δ :=
  (seeger_pacBayes_kl_of_pos P D ℓ hℓ hbinary m δ hδ₀).trans'
    (measure_mono fun _ hS hgood => hS ⟨hgood.1, fun _ _ => hgood.2⟩)

end MathlibExt.Probability.PACBayes
