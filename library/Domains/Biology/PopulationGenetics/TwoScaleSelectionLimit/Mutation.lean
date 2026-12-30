/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Model
import MathlibExt.Analysis.Numerical.OneSidedDifference
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.LinearCombination

/-!
# Accelerated within-group drift

The central difference samples two second derivatives and the backward difference samples
one first derivative. All three sampling points are interior, even in the cells touching
an endpoint. Only the continuous within-derivatives enter the uniform estimates.
-/

open Filter Set Topology
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- The mutation term is twice the Wright–Fisher generator with coefficient `-σ/2`,
expanded here for arbitrary real `x, σ` and real functions `f`. -/
public theorem mutation_eq (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mutation σ f x = x * (1 - x) * (deriv (deriv f) x - σ * deriv f x) := by
  unfold mutation MathlibExt.Biology.PopulationGenetics.Diffusion.generator
  ring

/-- Within-group generator of a single position test `f`, at size `n`, selection `σ/n`
and time acceleration `n`, including the zero rates at the two endpoints. -/
@[expose] public def siteDrift (n : ℕ+) (σ : ℝ) (f : ℝ → ℝ) (i : Fin (n.val + 1)) : ℝ :=
  let F := fun j => f (position n j)
  let a := (i.val : ℝ) * ((n : ℝ) - i.val)
  a * (F (Fin.ofNat (n.val + 1) (i.val + 1)) - F i) +
    (1 + σ / (n : ℝ)) * a * (F (Fin.ofNat (n.val + 1) (i.val - 1)) - F i)

variable {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1))

include hf

/-- In the interior, `derivWithin_of_mem_nhds` and `iteratedDerivWithin_eq_iteratedDeriv`
identify the first and second interval derivatives with the ordinary ones. -/
private lemma within_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) x = deriv f x ∧
    iteratedDerivWithin 2 f (Icc 0 1) x = deriv (deriv f) x := by
  refine ⟨derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by norm_num)) (Ioo_subset_Icc_self hx),
    show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- The mutation of a `C²` test on `[0,1]` is continuous there for any `σ`, without any
smoothness assumption on its extension to the real line. -/
public theorem continuousOn_mutation (σ : ℝ) : ContinuousOn (mutation σ f) (Icc 0 1) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h₁ := hf.continuousOn_derivWithin hu (by norm_num)
  have h₂ := hf.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hu
  refine ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
    (h₂.sub (continuousOn_const.mul h₁)) : ContinuousOn (fun x => x * (1 - x) *
      (iteratedDerivWithin 2 f (Icc 0 1) x - σ * derivWithin f (Icc 0 1) x)) _).congr ?_
  intro x hx
  rw [mutation_eq]
  rcases hx.1.eq_or_lt with rfl | hl
  · simp
  rcases hx.2.eq_or_lt with rfl | hr
  · simp
  obtain ⟨h, h'⟩ := within_eq hf ⟨hl, hr⟩
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, h, h']

/-- Specialize `MetaMathlibExt.exists_derivWithin_eq_oneSidedDifference_sub_remainder`
to a step from an interior point to a distinct point of `[0,1]` for a `C²` test there. -/
private lemma site_taylor {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hne : x ≠ y) : ∃ z ∈ uIoo x y, f y - f x =
      (y - x) * deriv f x + iteratedDerivWithin 2 f (Icc 0 1) z * (y - x) ^ 2 / 2 := by
  have hx' := Ioo_subset_Icc_self hx
  have hh := sub_ne_zero.mpr hne.symm
  have h := MetaMathlibExt.exists_derivWithin_eq_oneSidedDifference_sub_remainder (x := x)
    hh (by rw [add_sub_cancel]; exact hf.mono (uIcc_subset_Icc hx' hy))
  rw [add_sub_cancel] at h
  obtain ⟨z, hz, he⟩ := h
  refine ⟨z, hz, ?_⟩
  have hd := (hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by norm_num)
  rw [hd.derivWithin (uniqueDiffOn_uIcc hne x left_mem_uIcc)] at he
  rw [(within_eq hf (uIoo_subset_Ioo hx' hy hz)).2]
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at he
  linear_combination ((eq_div_iff hh).mp (eq_sub_iff_add_eq.mp he)).symm

private lemma stencil {x h : ℝ} (hh : 0 < h) (h₁ : 0 ≤ x - h) (h₂ : x + h ≤ 1) :
    ∃ a b c, a ∈ Ioo (x - h) (x + h) ∧ b ∈ Ioo (x - h) (x + h) ∧
      c ∈ Ioo (x - h) (x + h) ∧
      (f (x + h) - f x + (f (x - h) - f x)) / h ^ 2 =
        (iteratedDerivWithin 2 f (Icc 0 1) a + iteratedDerivWithin 2 f (Icc 0 1) b) / 2 ∧
      (f x - f (x - h)) / h = derivWithin f (Icc 0 1) c := by
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : x + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h₂⟩
  have hl : x - h ∈ Icc (0 : ℝ) 1 := ⟨h₁, by linarith⟩
  obtain ⟨a, ha, he⟩ := site_taylor hf hx hu (by linarith)
  obtain ⟨b, hb, he'⟩ := site_taylor hf hx hl (by linarith)
  have sub := Icc_subset_Icc h₁ (Ioo_subset_Icc_self hx).2
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope f (show x - h < x by linarith)
    (hf.continuousOn.mono sub) ((hf.differentiableOn (by norm_num)).mono
      (Ioo_subset_Icc_self.trans sub))
  rw [uIoo_of_lt (by linarith : x < x + h)] at ha
  rw [uIoo_of_gt (by linarith : x - h < x)] at hb
  refine ⟨a, b, c, ⟨by linarith [ha.1], ha.2⟩, ⟨hb.1, by linarith [hb.2]⟩,
    ⟨hc.1, by linarith [hc.2]⟩, ?_, ?_⟩
  · rw [div_eq_iff (by positivity : h ^ 2 ≠ 0), he, he']
    ring
  · rw [(within_eq hf ⟨by linarith [hc.1], by linarith [hc.2, hx.2]⟩).1, hd,
      show x - (x - h) = h by ring]

private lemma stencil_uniform (σ : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x h : ℝ), 0 < h → h < δ → 0 ≤ x - h → x + h ≤ 1 →
      |x * (1 - x) * ((f (x + h) - f x + (f (x - h) - f x)) / h ^ 2 -
        σ * ((f x - f (x - h)) / h)) - mutation σ f x| ≤ ε := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h₁ := (continuousOn_const (c := σ)).mul (hf.continuousOn_derivWithin hu (by norm_num))
  have h₂ := hf.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hu
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h₁) (ε / 2) (by positivity)
  obtain ⟨δ', hδ', H'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h₂) (ε / 2) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  intro x h hh hmin hl hr
  obtain ⟨a, b, c, ha, hb, hc, he, he'⟩ := stencil hf hh hl hr
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx' := Ioo_subset_Icc_self hx
  have sub := (Ioo_subset_Icc_self.trans (Icc_subset_Icc hl hr))
  have near (y) (hy : y ∈ Ioo (x - h) (x + h)) : dist y x < min δ δ' := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have ha' := H' a (sub ha) x hx' ((near a ha).trans_le (min_le_right _ _))
  have hb' := H' b (sub hb) x hx' ((near b hb).trans_le (min_le_right _ _))
  have hc' := H c (sub hc) x hx' ((near c hc).trans_le (min_le_left _ _))
  obtain ⟨hd, hd'⟩ := within_eq hf hx
  simp only [Pi.mul_apply, Real.dist_eq, abs_lt, hd, hd'] at ha' hb' hc'
  rw [he, he', mutation_eq, ← mul_sub, abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_of_nonneg (mul_nonneg hx'.1 (sub_nonneg.mpr hx'.2))]
  nlinarith [sq_nonneg x]

omit hf in
private lemma grid_stencil (n : ℕ+) (i : Fin (n.val + 1)) (σ : ℝ) (g : ℝ → ℝ)
    (hi : i.val ≠ 0) (hi' : i.val ≠ n.val) :
    let x : ℝ := position n i
    let h := (n : ℝ)⁻¹
    0 ≤ x - h ∧ x + h ≤ 1 ∧ siteDrift n σ g i = x * (1 - x) *
      ((g (x + h) - g x + (g (x - h) - g x)) / h ^ 2 - σ * ((g x - g (x - h)) / h)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hu : (position n (Fin.ofNat (n.val + 1) (i.val + 1)) : ℝ) =
      (position n i : ℝ) + (n : ℝ)⁻¹ := by
    change (((i.val + 1) % (n.val + 1) : ℕ) : ℝ) / n = (i.val : ℝ) / n + (n : ℝ)⁻¹
    rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_one, add_div, one_div]
  have hl : (position n (Fin.ofNat (n.val + 1) (i.val - 1)) : ℝ) =
      (position n i : ℝ) - (n : ℝ)⁻¹ := by
    change (((i.val - 1) % (n.val + 1) : ℕ) : ℝ) / n = (i.val : ℝ) / n - (n : ℝ)⁻¹
    rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), Nat.cast_one, sub_div, one_div]
  refine ⟨by rw [← hl]; exact (position n _).property.1,
    by rw [← hu]; exact (position n _).property.2, ?_⟩
  simp only [siteDrift, hu, hl]
  simp only [position]
  field_simp
  ring

/-- For a `C²` test on `[0,1]` and any `σ`, as the positive sizes tend to infinity,
the accelerated site drift approximates mutation uniformly over all grid positions. -/
public theorem siteDrift_uniform (σ : ℝ) {n : ℕ → ℕ+}
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i, |siteDrift (n k) σ f i - mutation σ f (position (n k) i)| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := stencil_uniform hf σ ε hε
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hn'.inv_tendsto_atTop.eventually (gt_mem_nhds hδ)] with k hk i
  have hp : 0 < (n k : ℝ) := by exact_mod_cast (n k).pos
  by_cases h₀ : i.val = 0
  · simpa [siteDrift, mutation_eq, position, h₀] using hε.le
  by_cases h₁ : i.val = (n k).val
  · simpa [siteDrift, mutation_eq, position, h₁, hp.ne'] using hε.le
  obtain ⟨hl, hr, heq⟩ := grid_stencil (n k) i σ f h₀ h₁
  rw [heq]
  exact h _ _ (inv_pos.mpr hp) hk hl hr

end Domains.Biology.PopulationGenetics.TwoScaleSelection
