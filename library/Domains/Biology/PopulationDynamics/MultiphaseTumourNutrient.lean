/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Monovary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constitutive laws for tumour and host tissue

The two tissues share a diffusion potential, a packing limit and a natural apoptosis rate.
This file gives the pointwise signs of their reaction terms and estimates for differences
of two states. It does not treat the evolution equations.

The model follows the constitutive hypotheses on the ATLAS page *Invariant bounds and L2
stability for a multiphase tumor–nutrient model*. The page credits A. Tosin,
*Initial/boundary-value problems of tumor growth within a host tissue*, arXiv:0911.5231
(2009), §2, H1–H7 (not read; unverified).
-/

@[expose] public section

open Set
open scoped ContDiff NNReal

namespace Domains.Biology.PopulationDynamics.MultiphaseTumourNutrient

/-- The two regions of the tissue model, indexed independently of the moving interface. -/
inductive Tissue where
  | tumour
  | host

/-- A real response $f$ is $\Phi$-Lipschitz on $s$ if some $L\ge 0$ satisfies
$|f(y)-f(x)|^2\le L(\Phi(y)-\Phi(x))(y-x)$ for all $x,y\in s$. -/
def PhiLipschitzOn (Φ f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s, (f y - f x) ^ 2 ≤ L * ((Φ y - Φ x) * (y - x))

/-- Constitutive data for both tissues. The packing limit $m$ lies in $(0,1]$ and the smooth,
strictly increasing diffusion potential vanishes at zero. Natural apoptosis, proliferation
and uptake rates are positive; the death coefficient is negative. On $[0,m]$ the two cell
responses are bounded, nonnegative and $\Phi$-Lipschitz, and the death response is nondecreasing.
Both vanish at zero and proliferation vanishes at $m$. Below zero the proliferation response
is nonnegative and the death response nonpositive; above $m$ these signs reverse.
The nutrient factors for proliferation and death are nonnegative and Lipschitz on $\mathbb R$.
The cell factor of uptake is nonnegative everywhere and $\Phi$-Lipschitz on $[0,m]$.
The nutrient factor of uptake vanishes at zero, is nonpositive below zero and is nonnegative
and nondecreasing on $[0,\infty)$. The nutrient factors are locally bounded on their respective
Lipschitz or monotonicity domains. -/
structure Model where
  m : ℝ
  m_mem : m ∈ Ioc (0 : ℝ) 1
  Φ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ Φ
  increasing : StrictMono Φ
  potential_zero : Φ 0 = 0
  δ : ℝ
  δ_pos : 0 < δ
  γp : Tissue → ℝ
  γd : Tissue → ℝ
  uptake : Tissue → ℝ
  γp_pos : ∀ a, 0 < γp a
  γd_neg : ∀ a, γd a < 0
  uptake_pos : ∀ a, 0 < uptake a
  fp : Tissue → ℝ → ℝ
  fd : Tissue → ℝ → ℝ
  fp_bdd : ∀ a, BddAbove (fp a '' Icc 0 m)
  fd_bdd : ∀ a, BddAbove (fd a '' Icc 0 m)
  fp_nonneg : ∀ a, ∀ x ∈ Icc 0 m, 0 ≤ fp a x
  fd_nonneg : ∀ a, ∀ x ∈ Icc 0 m, 0 ≤ fd a x
  fp_lip : ∀ a, PhiLipschitzOn Φ (fp a) (Icc 0 m)
  fd_lip : ∀ a, PhiLipschitzOn Φ (fd a) (Icc 0 m)
  fd_mono : ∀ a, MonotoneOn (fd a) (Icc 0 m)
  fp_zero : ∀ a, fp a 0 = 0
  fd_zero : ∀ a, fd a 0 = 0
  fp_max : ∀ a, fp a m = 0
  fp_below : ∀ a x, x < 0 → 0 ≤ fp a x
  fd_below : ∀ a x, x < 0 → fd a x ≤ 0
  fp_above : ∀ a x, m < x → fp a x ≤ 0
  fd_above : ∀ a x, m < x → 0 ≤ fd a x
  gp : Tissue → ℝ → ℝ
  gd : Tissue → ℝ → ℝ
  gp_nonneg : ∀ a c, 0 ≤ gp a c
  gd_nonneg : ∀ a c, 0 ≤ gd a c
  gp_lip : ∀ a, ∃ K : ℝ≥0, LipschitzWith K (gp a)
  gd_lip : ∀ a, ∃ K : ℝ≥0, LipschitzWith K (gd a)
  h : Tissue → ℝ → ℝ
  q : Tissue → ℝ → ℝ
  h_nonneg : ∀ a x, 0 ≤ h a x
  h_lip : ∀ a, PhiLipschitzOn Φ (h a) (Icc 0 m)
  q_zero : ∀ a, q a 0 = 0
  q_below : ∀ a c, c < 0 → q a c ≤ 0
  q_nonneg : ∀ a c, 0 ≤ c → 0 ≤ q a c
  q_mono : ∀ a, MonotoneOn (q a) (Ici 0)

namespace Model

variable (M : Model) (a : Tissue)

/-- The net cell source in tissue $a$ at cell ratio $x$ and nutrient concentration $c$:
$\gamma_a^p f_a^p(x)g_a^p(c)+\gamma_a^d f_a^d(x)g_a^d(c)-\delta x$. -/
noncomputable def cellRate (x c : ℝ) : ℝ :=
  M.γp a * M.fp a x * M.gp a c + M.γd a * M.fd a x * M.gd a c - M.δ * x

/-- The nutrient source in tissue $a$ at cell ratio $x$ and nutrient concentration $c$:
$-\lambda_a h_a(x)q_a(c)$, with uptake coefficient $\lambda_a$. -/
noncomputable def nutrientRate (x c : ℝ) : ℝ :=
  -(M.uptake a * M.h a x * M.q a c)

variable {x y c d : ℝ}

/-- For either tissue and any nutrient concentration the cell source is nonnegative
at nonpositive cell ratios and strictly negative at and above the packing limit. -/
theorem cellRate_sign (x c : ℝ) :
    (x ≤ 0 → 0 ≤ M.cellRate a x c) ∧ (M.m ≤ x → M.cellRate a x c < 0) := by
  constructor
  · intro hx
    rcases hx.eq_or_lt with rfl | hx
    · simp [cellRate, M.fp_zero, M.fd_zero]
    exact sub_nonneg.mpr <| (mul_nonpos_of_nonneg_of_nonpos M.δ_pos.le hx.le).trans <|
      add_nonneg (mul_nonneg (mul_nonneg (M.γp_pos a).le (M.fp_below a x hx)) (M.gp_nonneg a c))
        (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (M.γd_neg a).le (M.fd_below a x hx))
          (M.gd_nonneg a c))
  · intro hx
    have hp : M.fp a x ≤ 0 := hx.eq_or_lt.elim (fun e => e ▸ (M.fp_max a).le) (M.fp_above a x)
    have hd : 0 ≤ M.fd a x := by
      rcases hx.eq_or_lt with rfl | h
      · exact M.fd_nonneg a _ ⟨M.m_mem.1.le, le_rfl⟩
      · exact M.fd_above a x h
    apply sub_neg.mpr
    exact lt_of_le_of_lt (add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (M.γp_pos a).le hp)
        (M.gp_nonneg a c))
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (M.γd_neg a).le hd)
        (M.gd_nonneg a c))) (mul_pos M.δ_pos (M.m_mem.1.trans_le hx))

/-- In either tissue at any cell ratio, the nutrient source is nonnegative at nonpositive
concentrations and nonpositive at nonnegative concentrations. -/
theorem nutrientRate_sign (x c : ℝ) :
    (c ≤ 0 → 0 ≤ M.nutrientRate a x c) ∧ (0 ≤ c → M.nutrientRate a x c ≤ 0) := by
  have h := mul_nonneg (M.uptake_pos a).le (M.h_nonneg a x)
  constructor
  · intro hc
    rcases hc.eq_or_lt with rfl | hc
    · simp [nutrientRate, M.q_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h (M.q_below a c hc))
  · exact fun hc => neg_nonpos.mpr (mul_nonneg h (M.q_nonneg a c hc))

/-- For any two distinct cell ratios the diffusion pairing is strictly positive. -/
theorem diffusion_pos (hne : x ≠ y) : 0 < (M.Φ y - M.Φ x) * (y - x) := by
  rcases hne.lt_or_gt with h | h
  · exact mul_pos (sub_pos.mpr (M.increasing h)) (sub_pos.mpr h)
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (M.increasing h)) (sub_neg.mpr h)

/-- At fixed nutrient concentration in either tissue, the cell source difference paired
with the ratio difference is bounded above by the proliferation pairing minus the natural
apoptosis rate times the squared ratio difference, for ratios in the packing interval. -/
theorem cellRate_pair_le (hx : x ∈ Icc 0 M.m) (hy : y ∈ Icc 0 M.m) (c : ℝ) :
    (M.cellRate a y c - M.cellRate a x c) * (y - x) ≤
      M.γp a * M.gp a c * ((M.fp a y - M.fp a x) * (y - x)) - M.δ * (y - x) ^ 2 := by
  have hd : 0 ≤ (M.fd a y - M.fd a x) * (y - x) :=
    (monovaryOn_id_iff.mpr (M.fd_mono a)).sub_mul_sub_nonneg hx hy
  unfold cellRate
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (M.γd_neg a).le (M.gd_nonneg a c)) hd]

/-- In either tissue at fixed concentration, the squared difference of the cell sources
with natural apoptosis removed is bounded by a nonnegative multiple of the diffusion
pairing, uniformly over both ratios in the packing interval. -/
theorem exists_cellRate_bound (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc 0 M.m, ∀ y ∈ Icc 0 M.m,
      (M.cellRate a y c - M.cellRate a x c + M.δ * (y - x)) ^ 2 ≤
        K * ((M.Φ y - M.Φ x) * (y - x)) := by
  obtain ⟨P, hP, hp⟩ := M.fp_lip a
  obtain ⟨D, hD, hd⟩ := M.fd_lip a
  let p := M.γp a * M.gp a c
  let d := M.γd a * M.gd a c
  refine ⟨2 * (p ^ 2 * P + d ^ 2 * D), mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg (sq_nonneg _) hP) (mul_nonneg (sq_nonneg _) hD)), ?_⟩
  intro x hx y hy
  have he : M.cellRate a y c - M.cellRate a x c + M.δ * (y - x) =
      p * (M.fp a y - M.fp a x) + d * (M.fd a y - M.fd a x) := by
    unfold cellRate p d
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (hp x hx y hy) (sq_nonneg p),
    mul_le_mul_of_nonneg_left (hd x hx y hy) (sq_nonneg d),
    sq_nonneg (p * (M.fp a y - M.fp a x) - d * (M.fd a y - M.fd a x))]

/-- For nonnegative concentrations in either tissue, the nutrient source difference
paired with the concentration difference is bounded above by the contribution of the
change in cell factor alone, evaluated at the first concentration. -/
theorem nutrientRate_pair_le (x y : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (M.nutrientRate a y d - M.nutrientRate a x c) * (d - c) ≤
      (M.h a x - M.h a y) * (M.uptake a * M.q a c * (d - c)) := by
  have hq : 0 ≤ (M.q a d - M.q a c) * (d - c) :=
    (monovaryOn_id_iff.mpr (M.q_mono a)).sub_mul_sub_nonneg hc hd
  unfold nutrientRate
  linarith only [mul_nonneg (mul_nonneg (M.uptake_pos a).le (M.h_nonneg a y)) hq]

/-- For either tissue some nonnegative constant $L$ works for every scale $r\ge 0$,
ratios $x,y$ in the packing interval and concentrations $c,d\ge0$. Twice $r$ times the
nutrient source pairing is at most $r^2 L$ times the diffusion pairing plus
$[\lambda_a q_a(c)(d-c)]^2$. -/
theorem exists_nutrientRate_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 0 ≤ r → ∀ x ∈ Icc 0 M.m, ∀ y ∈ Icc 0 M.m,
      ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
        2 * r * ((M.nutrientRate a y d - M.nutrientRate a x c) * (d - c)) ≤
          r ^ 2 * L * ((M.Φ y - M.Φ x) * (y - x)) + (M.uptake a * M.q a c * (d - c)) ^ 2 := by
  obtain ⟨L, hL, hlip⟩ := M.h_lip a
  refine ⟨L, hL, ?_⟩
  intro r hr x hx y hy c d hc hd
  apply (mul_le_mul_of_nonneg_left (M.nutrientRate_pair_le a x y hc hd)
    (mul_nonneg zero_le_two hr)).trans
  rw [← mul_assoc, mul_assoc 2 r]
  apply (two_mul_le_add_sq _ _).trans
  rw [mul_pow, sub_sq_comm (M.h a x), mul_assoc (r ^ 2)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hlip x hx y hy) (sq_nonneg r)) _

end Model

end Domains.Biology.PopulationDynamics.MultiphaseTumourNutrient
