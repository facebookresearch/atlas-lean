/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ThreeStateAutomaton.StripBump
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A macroscopic bump of a three-state neural automaton and its coarse stability

Neurons sit on the ring $\mathbb S = \mathbb R / 2L\mathbb Z$ of circumference $2L > 0$ and
interact through the periodic difference of Gaussians $W$. An arc $[a, b)$ of the ring is split
into $3m$ equal strips whose neurons are refractory, quiescent and spiking in turn. This module
proves two results.

- For $a < b \le a + 2L$ and a positive gain $\kappa$, the synaptic input of the spiking neurons,
  integrated over the ring, converges uniformly to one third of the full convolution
  $\frac{\kappa}{3} \int_a^b W(x - y) \, dy$ as $m \to \infty$.
- For a nonzero gain $\kappa$, a width $\Delta$ with $\kappa \int_0^\Delta W(y) \, dy = 3h$ and
  $W(\Delta) \ne W(0)$, the threshold crossings of the macroscopic input near the bump edges
  $(0, \Delta)$ are given by a map with fixed point $(0, \Delta)$, whose derivative there has the
  eigenvalue $1$ along $(1, 1)$ and $\frac{W(0) + W(\Delta)}{W(0) - W(\Delta)}$ along $(-1, 1)$;
  when $W(0) > 0$ the second eigenvalue has modulus less than $1$ exactly when $W(\Delta) < 0$.

The stochastic network itself, multi-bump states and travelling waves are not treated here.

## Conventions

- The ring carries arc length, its Haar measure of total mass $2L$. The spiking set on the ring
  is the image of the spiking strips of $[a, b)$; this reading is introduced here.
- The threshold crossings are tracked on real lifts near $(0, \Delta)$, which is introduced here;
  coarse stability of the bump width means that the second eigenvalue has modulus less than $1$.

## References

* [D. Avitabile and K. C. A. Wedgwood, *Macroscopic coherent structures in a stochastic neural
  network: from interface dynamics to coarse-grained bifurcation
  analysis*][avitabile2017macroscopic] (not read; unverified).
-/

namespace Domains.Biology.Neuroscience.ThreeStateAutomaton

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- The integral over the image in the ring of a measurable set lying in one turn equals the
integral over the set. -/
private theorem setIntegral_image_coe {T : ℝ} [Fact (0 < T)] {a : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hSa : S ⊆ Ico a (a + T)) (f : AddCircle T → ℝ) :
    ∫ z in ((↑) : ℝ → AddCircle T) '' S, f z = ∫ y in S, f y := by
  have hmem (y : ℝ) (hy : y ∈ Ico a (a + T)) :
      (y : AddCircle T) ∈ ((↑) : ℝ → AddCircle T) '' S ↔ y ∈ S := by
    constructor
    · rintro ⟨s, hs, hsy⟩
      rwa [← (AddCircle.coe_eq_coe_iff_of_mem_Ico (hSa hs) hy).1 hsy]
    · exact fun hyS ↦ ⟨y, hyS, rfl⟩
  have hX : ((↑) : ℝ → AddCircle T) '' S = AddCircle.equivIco T a ⁻¹' (Subtype.val ⁻¹' S) := by
    ext z
    have h := hmem _ (AddCircle.equivIco T a z).2
    rw [AddCircle.coe_equivIco] at h
    simpa only [mem_preimage] using h
  have hXm : MeasurableSet (((↑) : ℝ → AddCircle T) '' S) := by
    rw [hX]
    exact (AddCircle.measurableEquivIco T a).measurable (measurable_subtype_coe hS)
  calc ∫ z in ((↑) : ℝ → AddCircle T) '' S, f z
      = ∫ z, (((↑) : ℝ → AddCircle T) '' S).indicator f z := (integral_indicator hXm).symm
    _ = ∫ y in Ioc a (a + T), (((↑) : ℝ → AddCircle T) '' S).indicator f y :=
        (AddCircle.integral_preimage T a _).symm
    _ = ∫ y in Ioo a (a + T), (((↑) : ℝ → AddCircle T) '' S).indicator f y :=
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm
    _ = ∫ y in Ioo a (a + T), S.indicator (fun y : ℝ ↦ f y) y := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy' := hmem y (Ioo_subset_Ico_self hy)
        by_cases hyS : y ∈ S
        · rw [indicator_of_mem hyS, indicator_of_mem (hy'.2 hyS)]
        · rw [indicator_of_notMem hyS, indicator_of_notMem (mt hy'.1 hyS)]
    _ = ∫ y in Ico a (a + T), S.indicator (fun y : ℝ ↦ f y) y :=
        setIntegral_congr_set Ioo_ae_eq_Ico
    _ = ∫ y in S, f y := by
        rw [integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.2 hSa]

/-- **Proposition 1 on the ring, for an arc of at most one turn.** On the ring $\mathbb S$ of
circumference $2L > 0$ with arc length, let $W$ be the periodic difference of Gaussians
$W(z) = A_1 \sqrt{B_1/L}\, e^{-4B_1 |z|^2} - A_2 \sqrt{B_2/L}\, e^{-4B_2 |z|^2}$ with real
parameters $A_1, B_1, A_2, B_2$, where $|z|$ is the distance from $z$ to $0$ on the ring, and let
$\kappa > 0$ and $a < b \le a + 2L$. Split $[a, b)$ into $3m$ equal strips, each containing its
left end, whose neurons are refractory, quiescent and spiking in turn, and let $X_1^m$ be the
image in the ring of the spiking strips, the third of every three. Then the inputs
$J_m(x) = \kappa \int_{X_1^m} W(x - y) \, dy$ converge uniformly in $x \in \mathbb S$ to
$J_b(x) = \frac{\kappa}{3} \int_a^b W(x - y) \, dy$ as $m \to \infty$.

The page requires only $a < b$; the hypothesis $b \le a + 2L$ is added here. The square root of
a negative number is read as $0$.

Source: as stated on the repository page
[Macroscopic bump and its coarse stability in a three-state neural automaton](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/coarse-bumps-in-a-three-state-neural-automaton/macroscopic-bump-and-its-coarse-stability-in-a-three-state-neural-automaton.md),
which credits [D. Avitabile and K. C. A. Wedgwood, *Macroscopic coherent structures in a stochastic
neural network: from interface dynamics to coarse-grained bifurcation analysis* (Proposition
1)][avitabile2017macroscopic] (not read; unverified). -/
public theorem tendstoUniformly_ringSpikingInput {L κ a b : ℝ} [Fact (0 < 2 * L)] (hκ : 0 < κ)
    (hab : a < b) (hb : b ≤ a + 2 * L) (A₁ B₁ A₂ B₂ : ℝ) :
    let W := synapticKernel L A₁ B₁ A₂ B₂
    TendstoUniformly
      (fun m (x : AddCircle (2 * L)) ↦
        κ * ∫ y in ((↑) : ℝ → AddCircle (2 * L)) '' phaseStrips a b m 2, W (x - y))
      (fun x ↦ κ / 3 * ∫ y in a..b, W (x - y)) atTop := by
  intro W
  have hL : 0 < L := by linarith [(Fact.out : (0 : ℝ) < 2 * L)]
  have hsub (m : ℕ) : phaseStrips a b m 2 ⊆ Ico a (a + 2 * L) := by
    intro y hy
    change y ∈ ⋃ j ∈ Finset.range m, Ico (a + (3 * (j : ℝ) + 2) * ((b - a) / (3 * m)))
      (a + (3 * (j : ℝ) + 2 + 1) * ((b - a) / (3 * m))) at hy
    simp only [mem_iUnion, Finset.mem_range, mem_Ico, exists_prop] at hy
    obtain ⟨j, hj, hy₁, hy₂⟩ := hy
    have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le j).trans_lt hj
    have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have hd : 0 ≤ (b - a) / (3 * m) := div_nonneg (sub_nonneg.2 hab.le) (by positivity)
    have hmd : 3 * (m : ℝ) * ((b - a) / (3 * m)) = b - a := by field_simp
    constructor
    · nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * j + 2) hd]
    · nlinarith [mul_le_mul_of_nonneg_right hj' hd]
  have hmeas (m : ℕ) : MeasurableSet (phaseStrips a b m 2) :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
  have heq : (fun m (x : AddCircle (2 * L)) ↦
      κ * ∫ y in ((↑) : ℝ → AddCircle (2 * L)) '' phaseStrips a b m 2, W (x - y)) =
      fun m x ↦ κ * ∫ y in phaseStrips a b m 2, W (x - y) := by
    funext m x
    rw [setIntegral_image_coe (hmeas m) (hsub m)]
  rw [heq]
  exact tendstoUniformly_synapticStripInput hL hκ hab A₁ B₁ A₂ B₂

/-- The macroscopic input through an antiderivative of the kernel. -/
private theorem bumpInput_eq {W : ℝ → ℝ} (hW : Continuous W) (κ a b x : ℝ) :
    bumpInput W κ a b x =
      κ / 3 * ((∫ t in (0 : ℝ)..x - a, W t) - ∫ t in (0 : ℝ)..x - b, W t) := by
  rw [bumpInput, intervalIntegral.integral_comp_sub_left (fun t ↦ W t) x,
    intervalIntegral.integral_interval_sub_left (hW.intervalIntegrable _ _)
      (hW.intervalIntegrable _ _)]

private theorem hasDerivAt_bumpInput {W : ℝ → ℝ} (hW : Continuous W) (κ a b x : ℝ) :
    HasDerivAt (fun x ↦ bumpInput W κ a b x) (κ / 3 * (W (x - a) - W (x - b))) x := by
  have hΦ (u : ℝ) : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, W t) (W u) u :=
    (hW.integral_hasStrictDerivAt 0 u).hasDerivAt
  simp_rw [bumpInput_eq hW]
  exact HasDerivAt.const_mul _ (HasDerivAt.sub (HasDerivAt.comp_sub_const x a (hΦ (x - a)))
    (HasDerivAt.comp_sub_const x b (hΦ (x - b))))

private theorem hasFDerivAt_bumpInput_arc {W : ℝ → ℝ} (hW : Continuous W) (κ x : ℝ)
    (ξ : ℝ × ℝ) :
    HasFDerivAt (fun ξ : ℝ × ℝ ↦ bumpInput W κ ξ.1 ξ.2 x)
      ((κ / 3 * -W (x - ξ.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (κ / 3 * W (x - ξ.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) ξ := by
  have hΦ (u : ℝ) : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, W t) (W u) u :=
    (hW.integral_hasStrictDerivAt 0 u).hasDerivAt
  simp_rw [bumpInput_eq hW]
  have h₁ := HasDerivAt.comp_hasFDerivAt ξ (hΦ (x - ξ.1))
    ((hasFDerivAt_const x ξ).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := ξ)))
  have h₂ := HasDerivAt.comp_hasFDerivAt ξ (hΦ (x - ξ.2))
    ((hasFDerivAt_const x ξ).sub (hasFDerivAt_snd (𝕜 := ℝ) (p := ξ)))
  refine ((h₁.sub h₂).const_mul (κ / 3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp
  ring

private theorem isInvertible_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : ℝ →L[ℝ] ℝ)).IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc), by
    ext; simp [ContinuousLinearEquiv.unitsEquivAut_apply]⟩

private theorem neg_inverse_comp_apply {c : ℝ} (hc : c ≠ 0) (A : ℝ × ℝ →L[ℝ] ℝ)
    (v : ℝ × ℝ) : (-(c • (1 : ℝ →L[ℝ] ℝ)).inverse ∘L A) v = -(A v / c) := by
  have he : ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc) : ℝ →L[ℝ] ℝ)) =
      c • (1 : ℝ →L[ℝ] ℝ) := by
    ext; simp [ContinuousLinearEquiv.unitsEquivAut_apply]
  rw [← he, ContinuousLinearMap.inverse_equiv]
  simp [ContinuousLinearEquiv.unitsEquivAut_apply_symm, div_eq_mul_inv]

/-- The crossing map for a continuous even kernel. -/
private theorem exists_crossingMap {W : ℝ → ℝ} (hW : Continuous W) (heven : ∀ r, W (-r) = W r)
    {κ h Δ : ℝ} (hκ : κ ≠ 0) (hwidth : κ * (∫ y in (0 : ℝ)..Δ, W y) = 3 * h)
    (hne : W Δ ≠ W 0) :
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (M : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      Ψ (0, Δ) = (0, Δ) ∧
      (∀ᶠ p in 𝓝 (((0 : ℝ), Δ), ((0 : ℝ), Δ)),
        (bumpInput W κ p.1.1 p.1.2 p.2.1 = h ∧ bumpInput W κ p.1.1 p.1.2 p.2.2 = h) ↔
          Ψ p.1 = p.2) ∧
      HasStrictFDerivAt Ψ M (0, Δ) ∧
      ∀ v : ℝ × ℝ, M v = ((W 0 * v.1 - W Δ * v.2) / (W 0 - W Δ),
        (W 0 * v.2 - W Δ * v.1) / (W 0 - W Δ)) := by
  have hd : W 0 - W Δ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hk3 : κ / 3 ≠ 0 := div_ne_zero hκ three_ne_zero
  let G : ℝ × ℝ → ℝ → ℝ := fun ξ x ↦ bumpInput W κ ξ.1 ξ.2 x
  let G₁ : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun ξ x ↦
    (κ / 3 * -W (x - ξ.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (κ / 3 * W (x - ξ.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let G₂ : ℝ × ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun ξ x ↦
    (κ / 3 * (W (x - ξ.1) - W (x - ξ.2))) • (1 : ℝ →L[ℝ] ℝ)
  have df₁ (u : (ℝ × ℝ) × ℝ) : ∀ᶠ v in 𝓝 u, HasFDerivAt (G · v.2) (G₁ v.1 v.2) v.1 :=
    Eventually.of_forall fun v ↦ hasFDerivAt_bumpInput_arc hW κ v.2 v.1
  have df₂ (u : (ℝ × ℝ) × ℝ) : ∀ᶠ v in 𝓝 u, HasFDerivAt (G v.1 ·) (G₂ v.1 v.2) v.2 := by
    refine Eventually.of_forall fun v ↦ ?_
    refine (HasDerivAt.hasFDerivAt (hasDerivAt_bumpInput hW κ v.1.1 v.1.2 v.2)).congr_fderiv ?_
    ext; simp [G₂]
  have cf₁ (u : (ℝ × ℝ) × ℝ) : ContinuousAt ↿G₁ u := by
    have : Continuous fun p : (ℝ × ℝ) × ℝ ↦
        (κ / 3 * -W (p.2 - p.1.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (κ / 3 * W (p.2 - p.1.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by fun_prop
    exact this.continuousAt
  have cf₂ (u : (ℝ × ℝ) × ℝ) : ContinuousAt ↿G₂ u := by
    have : Continuous fun p : (ℝ × ℝ) × ℝ ↦
        (κ / 3 * (W (p.2 - p.1.1) - W (p.2 - p.1.2))) • (1 : ℝ →L[ℝ] ℝ) := by fun_prop
    exact this.continuousAt
  have hc₁ : κ / 3 * (W (0 - 0) - W (0 - Δ)) ≠ 0 := by
    rw [sub_self, zero_sub, heven]; exact mul_ne_zero hk3 hd
  have hc₂ : κ / 3 * (W (Δ - 0) - W (Δ - Δ)) ≠ 0 := by
    rw [sub_zero, sub_self]; exact mul_ne_zero hk3 (sub_ne_zero.2 hne)
  let u₁ : (ℝ × ℝ) × ℝ := ((0, Δ), 0)
  let u₂ : (ℝ × ℝ) × ℝ := ((0, Δ), Δ)
  have if₁ : (G₂ u₁.1 u₁.2).IsInvertible := isInvertible_smul_one hc₁
  have if₂ : (G₂ u₂.1 u₂.2).IsInvertible := isInvertible_smul_one hc₂
  let ψ₁ := implicitFunctionOfBivariate (df₁ u₁) (df₂ u₁) (cf₁ u₁) (cf₂ u₁) if₁
  let ψ₂ := implicitFunctionOfBivariate (df₁ u₂) (df₂ u₂) (cf₁ u₂) (cf₂ u₂) if₂
  have hbase := bumpInput_endpoints heven hwidth 0
  simp only [zero_add] at hbase
  have E₁ := eventually_apply_eq_iff_implicitFunctionOfBivariate (df₁ u₁) (df₂ u₁) (cf₁ u₁)
    (cf₂ u₁) if₁
  have E₂ := eventually_apply_eq_iff_implicitFunctionOfBivariate (df₁ u₂) (df₂ u₂) (cf₁ u₂)
    (cf₂ u₂) if₂
  have D₁ := hasStrictFDerivAt_implicitFunctionOfBivariate (df₁ u₁) (df₂ u₁) (cf₁ u₁)
    (cf₂ u₁) if₁
  have D₂ := hasStrictFDerivAt_implicitFunctionOfBivariate (df₁ u₂) (df₂ u₂) (cf₁ u₂)
    (cf₂ u₂) if₂
  have hT₁ : Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1, p.2.1))
      (𝓝 (((0 : ℝ), Δ), ((0 : ℝ), Δ))) (𝓝 u₁) :=
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1, p.2.1)).tendsto _
  have hT₂ : Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1, p.2.2))
      (𝓝 (((0 : ℝ), Δ), ((0 : ℝ), Δ))) (𝓝 u₂) :=
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1, p.2.2)).tendsto _
  have hev : ∀ᶠ p in 𝓝 (((0 : ℝ), Δ), ((0 : ℝ), Δ)),
      (bumpInput W κ p.1.1 p.1.2 p.2.1 = h ∧ bumpInput W κ p.1.1 p.1.2 p.2.2 = h) ↔
        (ψ₁ p.1, ψ₂ p.1) = p.2 := by
    filter_upwards [hT₁.eventually E₁, hT₂.eventually E₂] with p hp₁ hp₂
    simp only [G, u₁, u₂, hbase.1, hbase.2] at hp₁ hp₂
    rw [hp₁, hp₂, Prod.ext_iff]
  have hD₁ (v : ℝ × ℝ) : (-(G₂ u₁.1 u₁.2).inverse ∘L G₁ u₁.1 u₁.2) v =
      (W 0 * v.1 - W Δ * v.2) / (W 0 - W Δ) := by
    rw [show G₂ u₁.1 u₁.2 = (κ / 3 * (W (0 - 0) - W (0 - Δ))) • (1 : ℝ →L[ℝ] ℝ) from rfl,
      neg_inverse_comp_apply hc₁]
    simp only [G₁, u₁, sub_self, zero_sub, heven]
    simp
    field_simp
    ring
  have hD₂ (v : ℝ × ℝ) : (-(G₂ u₂.1 u₂.2).inverse ∘L G₁ u₂.1 u₂.2) v =
      (W 0 * v.2 - W Δ * v.1) / (W 0 - W Δ) := by
    rw [show G₂ u₂.1 u₂.2 = (κ / 3 * (W (Δ - 0) - W (Δ - Δ))) • (1 : ℝ →L[ℝ] ℝ) from rfl,
      neg_inverse_comp_apply hc₂]
    simp only [G₁, u₂, sub_self, sub_zero]
    simp
    have hd' : W Δ - W 0 ≠ 0 := sub_ne_zero.2 hne
    field_simp
    ring
  refine ⟨fun ξ ↦ (ψ₁ ξ, ψ₂ ξ), _, ?_, hev, D₁.prodMk D₂, fun v ↦ ?_⟩
  · exact (hev.self_of_nhds).1 ⟨hbase.1, hbase.2⟩
  · rw [ContinuousLinearMap.prod_apply, hD₁, hD₂]

/-- **Coarse stability of the macroscopic bump.** On the ring of circumference $2L > 0$, let $W$
be the periodic difference of Gaussians
$W(r) = A_1 \sqrt{B_1/L}\, e^{-4B_1 |r|^2} - A_2 \sqrt{B_2/L}\, e^{-4B_2 |r|^2}$, read on real
lifts $r$, where $|r|$ is the distance from $r$ to the nearest multiple of $2L$, and let
$J_b(x, \xi_1, \xi_2) = \frac{\kappa}{3} \int_{\xi_1}^{\xi_2} W(x - y) \, dy$ be the macroscopic
input of the arc $[\xi_1, \xi_2]$ at $x$, with a gain $\kappa \ne 0$ and a threshold $h$. Let
$\Delta$ satisfy $3h = \kappa \int_0^\Delta W(y) \, dy$ and $W(\Delta) \ne W(0)$, and let
$\xi_* = (0, \Delta)$. Then there are a map $\Psi$ from pairs to pairs and a linear map $M$ with
the following properties. First, $\Psi(\xi_*) = \xi_*$, so the arc $[0, \Delta]$ reproduces its
own edges. Second, for $\xi$ and $\xi'$ near $\xi_*$, $J_b(\xi'_1, \xi_1, \xi_2) = h$ and
$J_b(\xi'_2, \xi_1, \xi_2) = h$ hold exactly when $\xi' = \Psi(\xi)$, so $\Psi$ is the
threshold-crossing map of the bump edges. Third, $\Psi$ is strictly differentiable at $\xi_*$
with derivative $M$, where $M v = \big(\frac{W(0) v_1 - W(\Delta) v_2}{W(0) - W(\Delta)},
\frac{W(0) v_2 - W(\Delta) v_1}{W(0) - W(\Delta)}\big)$. Fourth, $M(1, 1) = (1, 1)$, the
translation mode, and $M(-1, 1) = \lambda_2 (-1, 1)$, the width mode, where
$\lambda_2 = \frac{W(0) + W(\Delta)}{W(0) - W(\Delta)}$. Finally, if $W(0) > 0$, then
$|\lambda_2| < 1$, coarse stability of the width, holds exactly when $W(\Delta) < 0$.

The condition $W(\Delta) \ne W(0)$, under which the page's eigenvalue formula is defined, is
added here, and allowing any nonzero gain and any width $\Delta$, instead of $\kappa, h > 0$ and
$0 < \Delta < L$, is introduced here. The existence of the crossing map near $\xi_*$, by the
implicit function theorem, is derived here. The square root of a negative number is read as $0$.

Source: as stated on the repository page
[Macroscopic bump and its coarse stability in a three-state neural automaton](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/coarse-bumps-in-a-three-state-neural-automaton/macroscopic-bump-and-its-coarse-stability-in-a-three-state-neural-automaton.md),
which credits [D. Avitabile and K. C. A. Wedgwood, *Macroscopic coherent structures in a stochastic
neural network: from interface dynamics to coarse-grained bifurcation analysis* (the
bump-stability analysis)][avitabile2017macroscopic] (not read; unverified). -/
public theorem exists_crossingMap_hasStrictFDerivAt {L : ℝ} (hL : 0 < L) (A₁ B₁ A₂ B₂ : ℝ)
    {κ h Δ : ℝ} (hκ : κ ≠ 0)
    (hwidth : κ * (∫ y in (0 : ℝ)..Δ, synapticKernel L A₁ B₁ A₂ B₂ y) = 3 * h)
    (hne : synapticKernel L A₁ B₁ A₂ B₂ Δ ≠ synapticKernel L A₁ B₁ A₂ B₂ 0) :
    let W := fun r : ℝ ↦ synapticKernel L A₁ B₁ A₂ B₂ r
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (M : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      Ψ (0, Δ) = (0, Δ) ∧
      (∀ᶠ p in 𝓝 (((0 : ℝ), Δ), ((0 : ℝ), Δ)),
        (bumpInput W κ p.1.1 p.1.2 p.2.1 = h ∧ bumpInput W κ p.1.1 p.1.2 p.2.2 = h) ↔
          Ψ p.1 = p.2) ∧
      HasStrictFDerivAt Ψ M (0, Δ) ∧
      (∀ v : ℝ × ℝ, M v = ((W 0 * v.1 - W Δ * v.2) / (W 0 - W Δ),
        (W 0 * v.2 - W Δ * v.1) / (W 0 - W Δ))) ∧
      M (1, 1) = (1, 1) ∧
      M (-1, 1) = ((W 0 + W Δ) / (W 0 - W Δ)) • (-1, 1) ∧
      (0 < W 0 → (|(W 0 + W Δ) / (W 0 - W Δ)| < 1 ↔ W Δ < 0)) := by
  intro W
  have hW : Continuous W := (uniformContinuous_synapticKernel hL A₁ B₁ A₂ B₂).continuous
  have heven (r : ℝ) : W (-r) = W r := by
    simp only [W, synapticKernel, AddCircle.coe_neg, norm_neg]
  have hd : W 0 - W Δ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨Ψ, M, hfix, hev, hder, hM⟩ := exists_crossingMap hW heven hκ hwidth hne
  refine ⟨Ψ, M, hfix, hev, hder, hM, ?_, ?_, fun h0 ↦ ?_⟩
  · rw [hM]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp
  · rw [hM]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, smul_eq_mul] <;> field_simp <;> ring
  · rw [abs_div, div_lt_one (abs_pos.2 hd), ← sq_lt_sq]
    constructor
    · intro hlt
      by_contra hc
      nlinarith [mul_nonneg h0.le (not_lt.mp hc)]
    · intro hlt
      nlinarith [mul_neg_of_pos_of_neg h0 hlt]

end

end Domains.Biology.Neuroscience.ThreeStateAutomaton
