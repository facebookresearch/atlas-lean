/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Mathlib.Basic.NNReal.Basic

/-!
# Steady insulin and glucagon secretion in an islet

The model takes four normalized concentrations as inputs, not a time course of blood glucose.
-/

@[expose] public section

open scoped NNReal
open MathlibExt.Biology.Dynamics.GoldbeterKoshland (hill)

namespace Domains.Biology.Physiology.IsletSecretion

/-- The positive real half-saturation level `h` and exponent `n` of one Hill response. -/
structure HillParams where
  h : ℝ
  n : ℝ
  h_pos : 0 < h
  n_pos : 0 < n

/-- Five Hill parameter pairs for glucagon and glucose in the beta cell (`GB`, `gB`), insulin
in the alpha cell (`IA`) and the two outputs (`I`, `G`). The backgrounds `XB₀`, `XA₀`,
glucagon gain `mGB` and maximal insulin and glucagon rates `mI`, `mG` are positive reals.
The fraction `mg` of the alpha cell glucose signal subject to inhibition lies in `[0,1]`.

Source: [A. Brown and E. S. Tzanakakis, *Mathematical modeling clarifies the paracrine roles of
insulin and glucagon on the glucose-stimulated hormonal secretion of pancreatic alpha- and
beta-cells* (§2.1.1, Eqs. (1)–(4); §3.1, Fig. 2 and Table 1; Appendix)][brown2023paracrine]. -/
structure Params where
  GB : HillParams
  gB : HillParams
  IA : HillParams
  I : HillParams
  G : HillParams
  XB₀ : ℝ
  XA₀ : ℝ
  mGB : ℝ
  mg : ℝ
  mI : ℝ
  mG : ℝ
  XB₀_pos : 0 < XB₀
  XA₀_pos : 0 < XA₀
  mGB_pos : 0 < mGB
  mg_mem : mg ∈ Set.Icc (0 : ℝ) 1
  mI_pos : 0 < mI
  mG_pos : 0 < mG

/-- **Steady islet secretion.** With parameters `p`, take nonnegative concentrations divided
by their positive basal levels: glucose in beta and alpha cells separately (`xgB`, `xgA`),
glucagon in beta cells (`xG`) and insulin in alpha cells (`xI`). For each of the five labels
`j`, write `Hⱼ(s) = s^n / (h^n + s^n)` with its own positive `h`, `n`, including `Hⱼ(0) = 0`.
The net signals are `XB = xgB + mGB H_GB(xG) H_gB(xgB) + XB₀` and
`XA = xgA - (mg xgA + XA₀) H_IA(xI) + XA₀`. The ordered pair of nonnegative mass rates is
`(mI H_I(XB), mG H_G(XA))`, insulin first and glucagon second.

Source: [A. Brown and E. S. Tzanakakis, *Mathematical modeling clarifies the paracrine roles of
insulin and glucagon on the glucose-stimulated hormonal secretion of pancreatic alpha- and
beta-cells* (§2.1.1, Eqs. (1)–(4) and signal normalization; §3.1, Fig. 2 and Table 1;
Appendix, derivations of (3) and (4))][brown2023paracrine]. -/
noncomputable def secretion (p : Params) (xgB xgA xG xI : ℝ≥0) : ℝ≥0 × ℝ≥0 :=
  let rpowPos := @Real.rpow_pos_of_pos
  let H (q : HillParams) (s : ℝ≥0) : Set.Icc (0 : ℝ) 1 :=
    let hk := rpowPos q.h_pos q.n
    let hs := Real.rpow_nonneg s.coe_nonneg q.n
    let hd := add_pos_of_pos_of_nonneg hk hs
    ⟨hill q.n q.h s, div_nonneg hs hd.le, (div_le_one hd).2 (le_add_of_nonneg_left hk.le)⟩
  let XB : ℝ≥0 :=
    .mk ((xgB : ℝ) + p.mGB * (H p.GB xG).val * (H p.gB xgB).val + p.XB₀)
      (add_nonneg (add_nonneg xgB.coe_nonneg (mul_nonneg
        (mul_nonneg p.mGB_pos.le (H p.GB xG).property.1) (H p.gB xgB).property.1)) p.XB₀_pos.le)
  let inhibition := H p.IA xI
  let XA : ℝ≥0 :=
    .mk ((xgA : ℝ) - (p.mg * xgA + p.XA₀) * inhibition.val + p.XA₀) (by
      rw [sub_add_eq_add_sub]
      have h := add_nonneg (mul_nonneg p.mg_mem.1 xgA.coe_nonneg) p.XA₀_pos.le
      exact sub_nonneg.mpr ((mul_le_of_le_one_right h inhibition.property.2).trans
        (add_le_add_left (mul_le_of_le_one_left xgA.coe_nonneg p.mg_mem.2) _)))
  (.mk (p.mI * (H p.I XB).val) (mul_nonneg p.mI_pos.le (H p.I XB).property.1),
   .mk (p.mG * (H p.G XA).val) (mul_nonneg p.mG_pos.le (H p.G XA).property.1))

/-- When all four input signals vanish, insulin and glucagon secretion are the Hill responses
of the two positive backgrounds, scaled by the respective maximal rates. -/
theorem secretion_zero (p : Params) :
    ((secretion p 0 0 0 0).1 : ℝ) = p.mI * hill p.I.n p.I.h p.XB₀ ∧
    ((secretion p 0 0 0 0).2 : ℝ) = p.mG * hill p.G.n p.G.h p.XA₀ := by
  simp [secretion, hill, Real.zero_rpow p.GB.n_pos.ne', Real.zero_rpow p.IA.n_pos.ne']

end Domains.Biology.Physiology.IsletSecretion
