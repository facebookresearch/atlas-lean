/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.Taylor
public import MathlibExt.Probability.ItoFormula
public import Mathlib.Topology.Order.ProjIcc

/-!
# Itô's formula along one path

`ito_pathwise` is the deterministic core of Itô's formula for an Itô process whose path stays in an
interval `[c, d]`: it turns the convergence of five sums along uniform partitions into the formula.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

private theorem abs_sum_mul_le_sqrt (n : ℕ) (x y : ℕ → ℝ) :
    |∑ k ∈ Finset.range n, x k * y k| ≤
      Real.sqrt (∑ k ∈ Finset.range n, x k ^ 2) * Real.sqrt (∑ k ∈ Finset.range n, y k ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun k _ ↦ sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- **Itô's formula along one path.** Let `f` have derivatives `f1` and `f2` on `[c, d]`, with `f2`
continuous there, let `a` and `bb` be continuous, and let the continuous path `w` stay in `[c, d]`
on `[0, t]`, `t ≥ 0`. Along uniform partitions with `n = ns j → ∞` cells, let the increments of `w`
be `∫_{t_k}^{t_{k+1}} a(w) + dN_k + bb(w_k) dB_k`. If `∑ dN_k² → 0`, `∑ (dB_k² - t / n) → 0`,
`∑ f1(w_k) dN_k → 0`, `∑ f2(w_k) bb(w_k)² (dB_k² - t / n) → 0` and `∑ f1(w_k) bb(w_k) dB_k → Z`,
then `f(w t) - f(w 0) = ∫_0^t (f1(w) a(w) + f2(w) bb(w)² / 2) + Z`. -/
theorem ito_pathwise {f f1 f2 a bb : ℝ → ℝ} {c d t : ℝ} (hcd : c ≤ d) (ht : 0 ≤ t)
    (hf : ∀ x ∈ Set.Icc c d, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Set.Icc c d, HasDerivAt f1 (f2 x) x) (hf2 : ContinuousOn f2 (Set.Icc c d))
    (ha : Continuous a) (hbb : Continuous bb) {w : ℝ → ℝ} (hw : Continuous w)
    (hwc : ∀ s ∈ Set.Icc (0 : ℝ) t, w s ∈ Set.Icc c d) {ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) (dN dB : ℕ → ℕ → ℝ)
    (hdec : ∀ j, ∀ k < ns j, w (t * (k + 1) / ns j) - w (t * k / ns j) =
      (∫ s in (t * k / ns j)..(t * (k + 1) / ns j), a (w s)) + dN j k +
        bb (w (t * k / ns j)) * dB j k)
    (hN2 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j), dN j k ^ 2) atTop (𝓝 0))
    (hB2 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j), (dB j k ^ 2 - t / ns j)) atTop (𝓝 0))
    (hRem : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j), f1 (w (t * k / ns j)) * dN j k) atTop
      (𝓝 0))
    (hQv : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j),
      f2 (w (t * k / ns j)) * bb (w (t * k / ns j)) ^ 2 * (dB j k ^ 2 - t / ns j)) atTop (𝓝 0))
    {Z : ℝ} (hZ : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j),
      f1 (w (t * k / ns j)) * bb (w (t * k / ns j)) * dB j k) atTop (𝓝 Z)) :
    f (w t) - f (w 0) =
      (∫ s in (0 : ℝ)..t, (f1 (w s) * a (w s) + 1 / 2 * f2 (w s) * bb (w s) ^ 2)) + Z := by
  classical
  have hf1c : ContinuousOn f1 (Set.Icc c d) := fun x hx ↦
    (hf1 x hx).continuousAt.continuousWithinAt
  -- the globally continuous versions of `f1` and `f2`
  set g1 : ℝ → ℝ := fun x ↦ f1 (Set.projIcc c d hcd x) with hg1
  set g2 : ℝ → ℝ := fun x ↦ f2 (Set.projIcc c d hcd x) with hg2
  have hg1c : Continuous g1 := hf1c.domRestrict.comp continuous_projIcc
  have hg2c : Continuous g2 := hf2.domRestrict.comp continuous_projIcc
  have hg1w (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) : g1 (w s) = f1 (w s) := by
    simp only [hg1, Set.projIcc_of_mem hcd (hwc s hs)]
  have hg2w (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) : g2 (w s) = f2 (w s) := by
    simp only [hg2, Set.projIcc_of_mem hcd (hwc s hs)]
  obtain ⟨L2, hL2⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2
  obtain ⟨Cb, hCb⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    hbb.continuousOn
  obtain ⟨Ca, hCa⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (ha.comp hw).continuousOn
  have hL20 : 0 ≤ L2 := (norm_nonneg _).trans (hL2 c ⟨le_rfl, hcd⟩)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb c ⟨le_rfl, hcd⟩)
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0 ⟨le_rfl, ht⟩)
  -- the drift increments
  set dA : ℕ → ℕ → ℝ := fun j k ↦ ∫ s in (t * k / ns j)..(t * (k + 1) / ns j), a (w s)
    with hdA
  have hpos : ∀ᶠ j in atTop, 0 < ns j := hns.eventually (eventually_gt_atTop 0)
  have hmem {j k : ℕ} (hj : 0 < ns j) (hk : k < ns j) :
      t * k / ns j ∈ Set.Icc (0 : ℝ) t ∧ t * (k + 1) / ns j ∈ Set.Icc (0 : ℝ) t := by
    refine ⟨partition_mem ht hj hk.le, ?_⟩
    have := partition_mem ht hj (Nat.succ_le_of_lt hk)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using this
  have hdA_le {j k : ℕ} (hj : 0 < ns j) (hk : k < ns j) : |dA j k| ≤ Ca * (t / ns j) := by
    obtain ⟨h1, h2⟩ := hmem hj hk
    have hle : t * k / ns j ≤ t * (k + 1) / ns j := by
      have := partition_step (t := t) (n := ns j) (k := k)
      have : 0 ≤ t / ns j := by positivity
      linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t * k / ns j) (b := t * (k + 1) / ns j) (C := Ca) (f := fun s ↦ a (w s))
      (fun s hs ↦ hCa s (Set.uIcc_subset_Icc h1 h2 (Set.uIoc_subset_uIcc hs)))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle), partition_step] at hb
    exact hb
  have hA2 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j), dA j k ^ 2) atTop (𝓝 0) := by
    have hub : ∀ᶠ j in atTop, ∑ k ∈ Finset.range (ns j), dA j k ^ 2 ≤ Ca ^ 2 * t ^ 2 / ns j := by
      filter_upwards [hpos] with j hj
      calc _ ≤ ∑ _k ∈ Finset.range (ns j), (Ca * (t / ns j)) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have := hdA_le hj (Finset.mem_range.1 hk)
            calc dA j k ^ 2 = |dA j k| ^ 2 := (sq_abs _).symm
              _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = Ca ^ 2 * t ^ 2 / ns j := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have : (ns j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
            field_simp
    have hlim : Tendsto (fun j ↦ Ca ^ 2 * t ^ 2 / (ns j : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (Ca ^ 2 * t ^ 2)).comp hns
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun j ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) hub
  -- the quadratic sums of `dB` converge to `t`
  have hB2' : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j), dB j k ^ 2) atTop (𝓝 t) := by
    have hsum : ∀ᶠ j in atTop, ∑ k ∈ Finset.range (ns j), dB j k ^ 2 =
        ∑ k ∈ Finset.range (ns j), (dB j k ^ 2 - t / ns j) + t := by
      filter_upwards [hpos] with j hj
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ (by exact_mod_cast hj.ne' : (ns j : ℝ) ≠ 0)]
      ring
    simpa using (hB2.add_const t).congr' (hsum.mono fun j hj ↦ hj.symm)
  -- the quadratic sums of `dA + dN` vanish
  have hAN2 : Tendsto (fun j ↦ ∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2) atTop
      (𝓝 0) := by
    have hle : ∀ j, ∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2 ≤
        2 * ∑ k ∈ Finset.range (ns j), dA j k ^ 2 + 2 * ∑ k ∈ Finset.range (ns j), dN j k ^ 2 := by
      intro j
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (dA j k - dN j k)]
    have hlim : Tendsto (fun j ↦ 2 * ∑ k ∈ Finset.range (ns j), dA j k ^ 2 +
        2 * ∑ k ∈ Finset.range (ns j), dN j k ^ 2) atTop (𝓝 0) := by
      simpa using (hA2.const_mul 2).add (hN2.const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun j ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) hle
  -- bounded quadratic sums of `w`
  obtain ⟨MB, hMB⟩ := hB2'.bddAbove_range
  obtain ⟨MAN, hMAN⟩ := hAN2.bddAbove_range
  have hwq : ∀ j, ∑ k ∈ Finset.range (ns j), (w (t * (k + 1) / ns j) - w (t * k / ns j)) ^ 2 ≤
      2 * MAN + 2 * Cb ^ 2 * MB := by
    intro j
    rcases Nat.eq_zero_or_pos (ns j) with h0 | hj
    · simp only [h0, Finset.range_zero, Finset.sum_empty]
      have h1 : 0 ≤ MAN := (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans (hMAN ⟨j, rfl⟩)
      have h2 : 0 ≤ MB := (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans (hMB ⟨j, rfl⟩)
      positivity
    calc _ ≤ ∑ k ∈ Finset.range (ns j), (2 * (dA j k + dN j k) ^ 2 + 2 * Cb ^ 2 * dB j k ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' := Finset.mem_range.1 hk
          rw [hdec j k hk']
          have hbk : |bb (w (t * k / ns j))| ≤ Cb := by
            have := hCb _ (hwc _ (hmem hj hk').1)
            rwa [Real.norm_eq_abs] at this
          have h1 : (bb (w (t * k / ns j)) * dB j k) ^ 2 ≤ Cb ^ 2 * dB j k ^ 2 := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            calc bb (w (t * k / ns j)) ^ 2 = |bb (w (t * k / ns j))| ^ 2 := (sq_abs _).symm
              _ ≤ Cb ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbk 2
          nlinarith [sq_nonneg ((dA j k + dN j k) - bb (w (t * k / ns j)) * dB j k)]
      _ = 2 * ∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2 +
            2 * Cb ^ 2 * ∑ k ∈ Finset.range (ns j), dB j k ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * MAN + 2 * Cb ^ 2 * MB := by
          gcongr
          · exact hMAN ⟨j, rfl⟩
          · exact hMB ⟨j, rfl⟩
  -- the Taylor expansion
  have hT := tendsto_taylor_sum_sub_of_mem hf hf1 hf2 hw ht hwc hns hwq
  -- the drift sums
  have hD := (tendsto_sum_mul_integral (hg1c.comp hw) (ha.comp hw) ht).comp hns
  -- the Riemann sums
  have hR := (ProbabilityTheory.tendsto_sum_riemann_uniform
    (((hg2c.comp hw).mul ((hbb.comp hw).pow 2))) ht).comp hns
  -- the error terms in the quadratic part
  set E : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.range (ns j), f2 (w (t * k / ns j)) *
    ((dA j k + dN j k) ^ 2 + 2 * (dA j k + dN j k) * (bb (w (t * k / ns j)) * dB j k)) with hE
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have hbound : ∀ᶠ j in atTop, |E j| ≤ L2 * ∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2 +
        2 * L2 * Cb * (Real.sqrt (∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (ns j), dB j k ^ 2)) := by
      filter_upwards [hpos] with j hj
      calc |E j| ≤ ∑ k ∈ Finset.range (ns j), (L2 * (dA j k + dN j k) ^ 2 +
            2 * L2 * Cb * (|dA j k + dN j k| * |dB j k|)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
            have hk' := Finset.mem_range.1 hk
            have hw' := hwc _ (hmem hj hk').1
            have h2 : |f2 (w (t * k / ns j))| ≤ L2 := by
              have := hL2 _ hw'
              rwa [Real.norm_eq_abs] at this
            have hb : |bb (w (t * k / ns j))| ≤ Cb := by
              have := hCb _ hw'
              rwa [Real.norm_eq_abs] at this
            rw [abs_mul]
            calc _ ≤ L2 * |(dA j k + dN j k) ^ 2 +
                  2 * (dA j k + dN j k) * (bb (w (t * k / ns j)) * dB j k)| :=
                  mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
              _ ≤ L2 * ((dA j k + dN j k) ^ 2 +
                  2 * (|dA j k + dN j k| * (Cb * |dB j k|))) := by
                  refine mul_le_mul_of_nonneg_left ?_ hL20
                  refine (abs_add_le _ _).trans ?_
                  have habs : |2 * (dA j k + dN j k) * (bb (w (t * k / ns j)) * dB j k)| =
                      2 * (|dA j k + dN j k| * (|bb (w (t * k / ns j))| * |dB j k|)) := by
                    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                    ring
                  rw [abs_of_nonneg (sq_nonneg _), habs]
                  have h3 := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hb (abs_nonneg (dB j k)))
                    (abs_nonneg (dA j k + dN j k))
                  linarith
              _ = _ := by ring
        _ = L2 * ∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2 +
            2 * L2 * Cb * ∑ k ∈ Finset.range (ns j), |dA j k + dN j k| * |dB j k| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            refine (le_abs_self _).trans ?_
            have := abs_sum_mul_le_sqrt (ns j) (fun k ↦ |dA j k + dN j k|) (fun k ↦ |dB j k|)
            simpa only [sq_abs] using this
    have hlim : Tendsto (fun j ↦ L2 * ∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2 +
        2 * L2 * Cb * (Real.sqrt (∑ k ∈ Finset.range (ns j), (dA j k + dN j k) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (ns j), dB j k ^ 2))) atTop (𝓝 0) := by
      have h1 := hAN2.const_mul L2
      have h2 := ((Real.continuous_sqrt.tendsto 0).comp hAN2).mul
        ((Real.continuous_sqrt.tendsto t).comp hB2')
      have h3 := h2.const_mul (2 * L2 * Cb)
      simpa [Function.comp_def] using h1.add h3
    exact squeeze_zero_norm' (hbound.mono fun j hj ↦ by rwa [Real.norm_eq_abs]) hlim
  -- assemble the limits
  have hsum := ((((hT.add hD).add hRem).add hZ).add ((hQv.add hR).add hE0 |>.const_mul (1 / 2)))
  have hid : ∀ᶠ j in atTop, (f (w t) - f (w 0) - ∑ k ∈ Finset.range (ns j),
      (f1 (w (t * k / ns j)) * (w (t * (k + 1) / ns j) - w (t * k / ns j)) +
        (1 / 2) * f2 (w (t * k / ns j)) * (w (t * (k + 1) / ns j) - w (t * k / ns j)) ^ 2)) +
      (∑ k ∈ Finset.range (ns j), g1 (w (t * k / ns j)) *
        ∫ s in (t * k / ns j)..(t * (k + 1) / ns j), a (w s)) +
      (∑ k ∈ Finset.range (ns j), f1 (w (t * k / ns j)) * dN j k) +
      (∑ k ∈ Finset.range (ns j), f1 (w (t * k / ns j)) * bb (w (t * k / ns j)) * dB j k) +
      1 / 2 * ((∑ k ∈ Finset.range (ns j),
        f2 (w (t * k / ns j)) * bb (w (t * k / ns j)) ^ 2 * (dB j k ^ 2 - t / ns j)) +
        (∑ k ∈ Finset.range (ns j), g2 (w (t * k / ns j)) * bb (w (t * k / ns j)) ^ 2 *
          (t / ns j)) + E j) = f (w t) - f (w 0) := by
    filter_upwards [hpos] with j hj
    have hcell : ∀ k ∈ Finset.range (ns j),
        g1 (w (t * k / ns j)) * (∫ s in (t * k / ns j)..(t * (k + 1) / ns j), a (w s)) +
        f1 (w (t * k / ns j)) * dN j k +
        f1 (w (t * k / ns j)) * bb (w (t * k / ns j)) * dB j k +
        1 / 2 * (f2 (w (t * k / ns j)) * bb (w (t * k / ns j)) ^ 2 * (dB j k ^ 2 - t / ns j) +
          g2 (w (t * k / ns j)) * bb (w (t * k / ns j)) ^ 2 * (t / ns j) +
          f2 (w (t * k / ns j)) *
            ((dA j k + dN j k) ^ 2 + 2 * (dA j k + dN j k) * (bb (w (t * k / ns j)) * dB j k))) =
        f1 (w (t * k / ns j)) * (w (t * (k + 1) / ns j) - w (t * k / ns j)) +
          (1 / 2) * f2 (w (t * k / ns j)) * (w (t * (k + 1) / ns j) - w (t * k / ns j)) ^ 2 := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have hs := (hmem hj hk').1
      rw [hdec j k hk', hg1w _ hs, hg2w _ hs]
      simp only [hdA]
      ring
    have hS : ∑ k ∈ Finset.range (ns j),
        (f1 (w (t * k / ns j)) * (w (t * (k + 1) / ns j) - w (t * k / ns j)) +
          (1 / 2) * f2 (w (t * k / ns j)) * (w (t * (k + 1) / ns j) - w (t * k / ns j)) ^ 2) =
        (∑ k ∈ Finset.range (ns j), g1 (w (t * k / ns j)) *
          ∫ s in (t * k / ns j)..(t * (k + 1) / ns j), a (w s)) +
        (∑ k ∈ Finset.range (ns j), f1 (w (t * k / ns j)) * dN j k) +
        (∑ k ∈ Finset.range (ns j), f1 (w (t * k / ns j)) * bb (w (t * k / ns j)) * dB j k) +
        1 / 2 * ((∑ k ∈ Finset.range (ns j),
          f2 (w (t * k / ns j)) * bb (w (t * k / ns j)) ^ 2 * (dB j k ^ 2 - t / ns j)) +
          (∑ k ∈ Finset.range (ns j), g2 (w (t * k / ns j)) * bb (w (t * k / ns j)) ^ 2 *
            (t / ns j)) + E j) := by
      rw [← Finset.sum_congr rfl hcell, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hS]
    ring
  have hsum' := hsum.congr' hid
  have hlim := tendsto_nhds_unique hsum' tendsto_const_nhds
  have hsub (s : ℝ) (hs : s ∈ Set.uIcc 0 t) : s ∈ Set.Icc (0 : ℝ) t := by
    rwa [Set.uIcc_of_le ht] at hs
  have hc1 : ContinuousOn (fun s ↦ f1 (w s) * a (w s)) (Set.uIcc 0 t) :=
    (hf1c.comp hw.continuousOn fun s hs ↦ hwc s (hsub s hs)).mul (ha.comp hw).continuousOn
  have hc2 : ContinuousOn (fun s ↦ f2 (w s) * bb (w s) ^ 2) (Set.uIcc 0 t) :=
    (hf2.comp hw.continuousOn fun s hs ↦ hwc s (hsub s hs)).mul
      ((hbb.comp hw).pow 2).continuousOn
  have hI1 : ∫ s in (0 : ℝ)..t, (g1 ∘ w) s * (a ∘ w) s =
      ∫ s in (0 : ℝ)..t, f1 (w s) * a (w s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp only [Function.comp_apply, hg1w s (hsub s hs)]
  have hI2 : ∫ s in (0 : ℝ)..t, (g2 ∘ w) s * (bb ∘ w) s ^ 2 =
      ∫ s in (0 : ℝ)..t, f2 (w s) * bb (w s) ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp only [Function.comp_apply, hg2w s (hsub s hs)]
  have hsplit : ∫ s in (0 : ℝ)..t, (f1 (w s) * a (w s) + 1 / 2 * f2 (w s) * bb (w s) ^ 2) =
      (∫ s in (0 : ℝ)..t, f1 (w s) * a (w s)) +
        1 / 2 * ∫ s in (0 : ℝ)..t, f2 (w s) * bb (w s) ^ 2 := by
    have h2 : IntervalIntegrable (fun s ↦ 1 / 2 * (f2 (w s) * bb (w s) ^ 2))
        MeasureTheory.volume 0 t := (hc2.intervalIntegrable).const_mul _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      hc1.intervalIntegrable h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hsplit, ← hI1, ← hI2, ← hlim]
  simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
  ring

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
