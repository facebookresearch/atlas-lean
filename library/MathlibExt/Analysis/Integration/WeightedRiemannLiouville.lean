/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.ContinuousMapZero
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Weighted Riemann–Liouville operators on paths vanishing at the left endpoint

Rescaling to a fixed interval puts the singularity in an integrable weight independent of the
path and the evaluation point. When the weighted path is a positive power of the distance from
the left endpoint, its image is another such power times a positive constant. For orders between
zero and one the range therefore contains all polynomials vanishing at the left endpoint.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContinuousMapZero

namespace WeightedRiemannLiouville

variable {v T γ β : ℝ}

-- Locally in the parameter, the sup norm of the continuous factor gives a common bound.
private lemma continuous_average {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {g : X → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous fun x => ∫ u in (0 : ℝ)..1, w u * g x u := by
  let G : C(X × Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun p => g p.1 p.2, hg.comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  rw [continuous_iff_continuousAt]
  intro x
  let M := ‖G.curry x‖ + 1
  have hM : ∀ᶠ y in 𝓝 x, ‖G.curry y‖ < M :=
    G.curry.continuous.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine intervalIntegral.continuousAt_of_dominated_interval ?_ ?_ (hw.norm.mul_const M) ?_
  · refine Eventually.of_forall fun y => hw.def'.aestronglyMeasurable.mul ?_
    exact (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hM] with y hy
    refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (((G.curry y).norm_coe_le_norm
      ⟨u, hu.1.le, hu.2⟩).trans hy.le) (norm_nonneg _)
  · exact Eventually.of_forall fun u _ =>
      (continuous_const.mul (hg.comp (continuous_id.prodMk continuous_const))).continuousAt

private lemma rescale {g : ℝ → ℝ} {t : ℝ} (hv : 0 < v) (ht : v ≤ t) (hγ : 0 < γ)
    (hg : Continuous g) (hz : ∀ s ≤ v, g s = 0) :
    IntervalIntegrable (fun s => (t - s) ^ (γ - 1) * g s) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, (t - s) ^ (γ - 1) * g s) =
        (t - v) ^ γ * ∫ u in (0 : ℝ)..1, u ^ (γ - 1) * g (t - (t - v) * u) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun s => (t - s) ^ (γ - 1) * g s) volume a b := by
    have hp := intervalIntegral.intervalIntegrable_rpow' (a := t - a) (b := t - b)
      (r := γ - 1) (by linarith)
    apply IntervalIntegrable.mul_continuousOn _ hg.continuousOn
    simpa only [sub_sub_cancel] using hp.comp_sub_left t
  refine ⟨hi _ _, ?_⟩
  have hzero : (∫ s in (0 : ℝ)..v, (t - s) ^ (γ - 1) * g s) = 0 := by
    apply intervalIntegral.integral_zero_ae
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hv.le] at hs
    rw [hz s hs.2, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 v) (hi v t), hzero, zero_add]
  have hsub := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1)
    (fun s => (t - s) ^ (γ - 1) * g s) (t - v) t
  simp only [smul_eq_mul, mul_one, sub_sub_cancel, mul_zero, sub_zero] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have he : (t - v) ^ γ = (t - v) * (t - v) ^ (γ - 1) := by
    simpa only [Real.rpow_one, show (1 : ℝ) + (γ - 1) = γ by ring] using
      Real.rpow_add' (sub_nonneg.mpr ht) (y := 1) (z := γ - 1) (by linarith)
  dsimp only
  rw [Real.mul_rpow (sub_nonneg.mpr ht) hu.1, he]
  ring

-- Weierstrass approximation followed by the continuous projection f ↦ f - f(v).
private lemma dense_of_monomials [Zero (Icc v T)] (hzero : (0 : Icc v T).val = v)
    (L : C(Icc v T, ℝ)₀ → C(Icc v T, ℝ)₀)
    (hadd : ∀ f g t, L (f + g) t = L f t + L g t)
    (hpow : ∀ (n : ℕ) (c : ℝ), ∃ f, ∀ t, L f t = c * (t.val - v) ^ (n + 1)) :
    DenseRange L := by
  have hp (p : Polynomial ℝ) : ∃ f, ∀ t, L f t = p.eval (t.val - v) - p.eval 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨f, hf⟩ := hp
      obtain ⟨g, hg⟩ := hq
      refine ⟨f + g, fun t => ?_⟩
      rw [hadd, hf, hg, Polynomial.eval_add, Polynomial.eval_add]
      ring
    | monomial n c =>
      cases n with
      | zero =>
        obtain ⟨f, hf⟩ := hpow 0 0
        exact ⟨f, fun t => by simp [hf]⟩
      | succ n => simpa only [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero _), mul_zero,
          sub_zero] using hpow n c
  let P : C(Icc v T, ℝ) → C(Icc v T, ℝ)₀ := fun f =>
    ⟨⟨fun t => f t - f 0, f.continuous.sub continuous_const⟩, sub_self _⟩
  have hP : Continuous P := by
    rw [ContinuousMapZero.isEmbedding_toContinuousMap.continuous_iff]
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : C(Icc v T, ℝ) × Icc v T => p.1 p.2 - p.1 0
    fun_prop
  intro g
  have hm := continuousMap_mem_polynomialFunctions_closure v T (g : C(Icc v T, ℝ))
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, polynomialFunctions_coe] at hm
  refine closure_mono ?_ (image_closure_subset_closure_image hP
    ⟨(g : C(Icc v T, ℝ)), hm, ?_⟩)
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨f, hf⟩ := hp (Polynomial.taylor v p)
    refine ⟨f, ContinuousMapZero.ext fun t => ?_⟩
    change L f t = p.eval t.val - p.eval (0 : Icc v T).val
    rw [hf, Polynomial.taylor_eval, Polynomial.taylor_eval, sub_add_cancel, zero_add, hzero]
  · exact ContinuousMapZero.ext fun t => show g t - g 0 = g t by rw [map_zero, sub_zero]

variable [Zero (Icc v T)]

-- Projecting to [v,T] extends the weighted path continuously and by zero to the left.
private noncomputable def weighted (h : v ≤ T) (β : ℝ) (f : C(Icc v T, ℝ)₀) (s : ℝ) : ℝ :=
  (projIcc v T h s).val ^ β * f (projIcc v T h s)

private lemma continuous_weighted (h : v ≤ T) (hv : 0 < v) (β : ℝ) :
    Continuous (Function.uncurry (weighted h β)) := by
  have hc : Continuous fun p : C(Icc v T, ℝ)₀ × ℝ => projIcc v T h p.2 :=
    continuous_projIcc.comp continuous_snd
  exact (hc.subtype_val.rpow_const (fun p =>
    Or.inl (hv.trans_le (projIcc v T h p.2).property.1).ne')).mul (continuous_fst.eval hc)

private noncomputable def value (h : v ≤ T) (γ β : ℝ) (f : C(Icc v T, ℝ)₀) (t : Icc v T) : ℝ :=
  (Real.Gamma γ)⁻¹ * ((t.val - v) ^ γ *
    ∫ u in (0 : ℝ)..1, u ^ (γ - 1) * weighted h β f (t.val - (t.val - v) * u))

private lemma continuous_value (h : v ≤ T) (hv : 0 < v) (hγ : 0 < γ) (β : ℝ) :
    Continuous (Function.uncurry (value h γ β)) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := γ - 1)
    (by linarith)
  refine continuous_const.mul (((continuous_snd.subtype_val.sub continuous_const).rpow_const
    (fun _ => Or.inr hγ.le)).mul (continuous_average hi ?_))
  exact (continuous_weighted h hv β).comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.subtype_val.sub
      ((continuous_fst.snd.subtype_val.sub continuous_const).mul continuous_snd)))

-- The normalizing integral is a beta integral; only its strict positivity is needed.
private lemma monomial (h : v ≤ T) (hv : 0 < v) (hzero : (0 : Icc v T).val = v)
    (hγ : 0 < γ) (hγ' : γ < 1) (β : ℝ) (n : ℕ) (c : ℝ) :
    ∃ f, ∀ t : Icc v T, value h γ β f t = c * (t.val - v) ^ (n + 1) := by
  let a := (↑(n + 1) : ℝ) - γ
  have ha : 0 < a := by dsimp [a]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  let B := ∫ u in (0 : ℝ)..1, u ^ (γ - 1) * (1 - u) ^ a
  have hB : 0 < B := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ zero_lt_one
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
        ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr ha.le)).continuousOn
    · intro u hu
      exact mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
  let D := c * Real.Gamma γ / B
  let f : C(Icc v T, ℝ)₀ :=
    ⟨⟨fun s => D * (s.val - v) ^ a / s.val ^ β,
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).rpow_const
        (fun _ => Or.inr ha.le))).div (continuous_subtype_val.rpow_const
          (fun s => Or.inl (hv.trans_le s.property.1).ne'))
            (fun s => (Real.rpow_pos_of_pos (hv.trans_le s.property.1) β).ne')⟩,
      by simp [hzero, Real.zero_rpow ha.ne']⟩
  refine ⟨f, fun t => ?_⟩
  have ht := sub_nonneg.mpr t.property.1
  have he : (∫ u in (0 : ℝ)..1, u ^ (γ - 1) * weighted h β f (t.val - (t.val - v) * u)) =
      D * (t.val - v) ^ a * B := by
    unfold B
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hs : t.val - (t.val - v) * u ∈ Icc v T := by
      constructor
      · nlinarith [mul_nonneg ht (sub_nonneg.mpr hu.2)]
      · exact (sub_le_self _ (mul_nonneg ht hu.1)).trans t.property.2
    dsimp only [weighted]
    rw [projIcc_of_mem h hs]
    dsimp only [f, ContinuousMapZero.coe_mk, ContinuousMap.coe_mk]
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hv.trans_le hs.1) β).ne',
      show t.val - (t.val - v) * u - v = (t.val - v) * (1 - u) by ring,
      Real.mul_rpow ht (sub_nonneg.mpr hu.2)]
    ring
  have hpow : (t.val - v) ^ γ * (t.val - v) ^ a = (t.val - v) ^ (n + 1) := by
    rw [← Real.rpow_add' ht (show γ + a ≠ 0 from (add_pos hγ ha).ne'),
      show γ + a = (↑(n + 1) : ℝ) by dsimp [a]; ring, Real.rpow_natCast]
  unfold value
  rw [he, ← hpow]
  have hΓ := (Real.Gamma_pos_of_pos hγ).ne'
  unfold D
  field_simp

private lemma operator (h : v ≤ T) (hv : 0 < v) (hzero : (0 : Icc v T).val = v)
    (hγ : 0 < γ) (hγ' : γ < 1) (β : ℝ) :
    ∃ L : C(Icc v T, ℝ)₀ → C(Icc v T, ℝ)₀,
      (∀ f t, L f t = value h γ β f t) ∧ Continuous L ∧ DenseRange L := by
  have hc := continuous_value h hv hγ β
  let L : C(Icc v T, ℝ)₀ → C(Icc v T, ℝ)₀ := fun f =>
    ⟨⟨value h γ β f, hc.comp (continuous_const.prodMk continuous_id)⟩,
      by
        change value h γ β f 0 = 0
        simp [value, hzero, Real.zero_rpow hγ.ne']⟩
  refine ⟨L, fun _ _ => rfl, ?_, dense_of_monomials hzero L ?_ (monomial h hv hzero hγ hγ' β)⟩
  · rw [ContinuousMapZero.isEmbedding_toContinuousMap.continuous_iff]
    exact ContinuousMap.continuous_of_continuous_uncurry _ hc
  · intro f g t
    have hi (k : C(Icc v T, ℝ)₀) : IntervalIntegrable
        (fun u => u ^ (γ - 1) * weighted h β k (t.val - (t.val - v) * u)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
        ((continuous_weighted h hv β).comp
          (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id)))).continuousOn
    change value h γ β (f + g) t = value h γ β f t + value h γ β g t
    unfold value
    rw [← mul_add, ← mul_add, ← intervalIntegral.integral_add (hi f) (hi g)]
    simp only [weighted, add_apply, mul_add]

end WeightedRiemannLiouville

public section

namespace WantedExt.Economics.Finance

open WeightedRiemannLiouville

/-- **Dense range of a weighted Riemann–Liouville operator.** Let $0<v<T$ and $0<H<1/2$.
On real continuous functions on $[v,T]$ vanishing at $v$, give the domain and codomain the
uniform topology. For $(\gamma,\beta)$ equal to either $(1/2-H,H-1/2)$ or
$(2H,1/2-H)$, multiply a path $f$ by $s^\beta$, extend by zero below $v$, and apply the
Riemann–Liouville integral of order $\gamma$ from $0$ to $t$. The integral is well-defined;
the resulting map takes values in the same path space, is continuous and has dense range.

The left endpoint serves as `0` in Mathlib's `ContinuousMapZero`. `IntervalIntegrable`
requires that the integral actually exists; its value is unchanged by the convention for
`Real.rpow` at the single point $s=t$. Both exponent pairs have $\gamma-1>-1$.

Source: P. Guasoni, M. Rásonyi and W. Schachermayer, *Consistent price systems and face-lifting
pricing under transaction costs*, Ann. Appl. Probab. 18(2) (2008), 491–520,
[§4.2, Lemmas 4.3 and 4.4](https://arxiv.org/pdf/0803.4416) (pp. 23–24 of the electronic
reprint). The normalized integral is defined immediately before Lemma 4.3. -/
theorem weighted_riemannLiouville_denseRange (v T H : ℝ)
    (hv : 0 < v) (hvT : v < T) (hH : 0 < H) (hHhalf : H < 1 / 2)
    (γ β : ℝ) (hpair : (γ, β) = (1 / 2 - H, H - 1 / 2) ∨ (γ, β) = (2 * H, 1 / 2 - H)) :
    letI : Zero (Set.Icc v T) := ⟨⟨v, le_rfl, hvT.le⟩⟩
    let kernel (f : C(Set.Icc v T, ℝ)₀) (t : Set.Icc v T) (s : ℝ) : ℝ :=
      (t.val - s) ^ (γ - 1) *
        (if hs : s ∈ Set.Icc v T then s ^ β * f ⟨s, hs⟩ else 0)
    (∀ (f : C(Set.Icc v T, ℝ)₀) (t : Set.Icc v T),
      IntervalIntegrable (kernel f t) volume 0 t.val) ∧
    ∃ L : C(Set.Icc v T, ℝ)₀ → C(Set.Icc v T, ℝ)₀,
      (∀ f t, L f t = (Real.Gamma γ)⁻¹ * ∫ s in 0..t.val, kernel f t s) ∧
      Continuous L ∧ DenseRange L := by
  have hγ : 0 < γ ∧ γ < 1 := by
    rcases hpair with h | h <;> have he := congrArg Prod.fst h <;>
      dsimp only at he <;> constructor <;> linarith
  let instZero : Zero (Icc v T) := ⟨⟨v, le_rfl, hvT.le⟩⟩
  intro kernel
  have hz (f : C(Icc v T, ℝ)₀) (s : ℝ) (hs : s ≤ v) : weighted hvT.le β f s = 0 := by
    rw [weighted, projIcc_of_le_left hvT.le hs]
    change v ^ β * f 0 = 0
    rw [map_zero, mul_zero]
  have he (f : C(Icc v T, ℝ)₀) (t : Icc v T) :
      IntervalIntegrable (kernel f t) volume 0 t.val ∧
        value hvT.le γ β f t = (Real.Gamma γ)⁻¹ * ∫ s in (0 : ℝ)..t.val, kernel f t s := by
    have hc : Continuous (weighted hvT.le β f) :=
      (continuous_weighted hvT.le hv β).comp (continuous_const.prodMk continuous_id)
    obtain ⟨hi, hi'⟩ := rescale hv t.property.1 hγ.1 hc (hz f)
    have heq (s : ℝ) (hs : s ≤ t.val) :
        (t.val - s) ^ (γ - 1) * weighted hvT.le β f s = kernel f t s := by
      dsimp only [kernel]
      split_ifs with hs'
      · rw [weighted, projIcc_of_mem hvT.le hs']
      · rw [hz f s (le_of_not_ge fun h => hs' ⟨h, hs.trans t.property.2⟩)]
    have ht := (hv.trans_le t.property.1).le
    constructor
    · refine IntervalIntegrable.congr ?_ hi
      rw [uIoc_of_le ht]
      exact fun s hs => heq s hs.2
    · unfold value
      rw [← hi']
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact fun s hs => heq s hs.2
  obtain ⟨L, hL, hcont, hdense⟩ := operator hvT.le hv (by rfl) hγ.1 hγ.2 β
  exact ⟨fun f t => (he f t).1, L, fun f t => (hL f t).trans (he f t).2, hcont, hdense⟩

end WantedExt.Economics.Finance
