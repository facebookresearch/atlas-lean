/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/DuffinSchaefferConjecture.lean` (leanprover/lean-eval),
problem `annals_duffin_schaeffer_conjecture` at commit 38361be884302c7edce1908c4aef8296eb2cb27e.
Copyright 2026 Lean FRO, LLC.
Authors: Katerina Hristova, Kevin Buzzard
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The statement of Corollary 3, whose lower bound `le_dimH_𝒜_of_massTransference` proves, is
adapted from this source. The proof is new.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.HausdorffDimension.UpperBound
public import MathlibExt.NumberTheory.DuffinSchaeffer.MassTransference

/-!
# The Duffin–Schaeffer set: Hausdorff dimension

This file proves the lower bound in Corollary 3 of D. Koukoulopoulos and J. Maynard (*On the
Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), 251–307),
$\min(s(\psi), 1) \le \dim_{\mathcal{H}} \mathcal{A}(\psi)$, assuming their Theorem 1 and the mass
transference principle of V. Beresnevich and S. Velani in dimension form.

## Main statements

* `le_dimH_𝒜_of_massTransference`: $\min(s(\psi), 1) \le \dim_{\mathcal{H}} \mathcal{A}(\psi)$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

open NNReal ENNReal _root_.MeasureTheory Filter Set Metric
open scoped Nat Topology

variable {ψ : ℕ+ → ℝ≥0}

private lemma le_dimH_𝒜_of_lt
    (hmtp : MathlibExt.NumberTheory.DuffinSchaeffer.MassTransferenceDimStatement)
    (h : Theorem1Statement)
    (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) {β : ℝ≥0} (hβ0 : 0 < β) (hβs : β < s_inf ψ)
    (hβ1 : β ≤ 1) : (β : ℝ≥0∞) ≤ dimH (𝒜 ψ) := by
  set θ : ℕ+ → ℝ≥0 := fun q ↦ q * (ψ q / q) ^ (β : ℝ) with hθ
  have hθs : ¬ Summable fun q ↦ (θ q * φ q) / q := by
    refine fun hs ↦ not_summable_of_lt_s_inf hβs (hs.congr fun q ↦ ?_)
    have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast q.ne_zero
    simp only [θ]
    field_simp
    rfl
  obtain ⟨hmeas, hvol⟩ := h θ hθs
  have hae : ∀ᵐ y ∂volume, y ∈ Icc (0 : ℝ) 1 → y ∈ 𝒜 θ := by
    have h0 : volume (Icc (0 : ℝ) 1 \ 𝒜 θ) = 0 := by
      rw [measure_sdiff (fun y (hy : y ∈ 𝒜 θ) ↦ hy.1) hmeas.nullMeasurableSet
          (by rw [hvol]; exact one_ne_top),
        hvol, Real.volume_Icc]
      simp
    rw [ae_iff]
    convert h0 using 2
    ext y
    simp [not_imp, and_assoc]
  have hratio (q : ℕ+) : (ψ q : ℝ) / q ≤ (q : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    gcongr
    exact_mod_cast (hψ q).2.trans (by norm_num)
  let ι := {p : ℕ × ℕ+ // Nat.Coprime p.1 p.2 ∧ p.1 ≤ 2 * (p.2 : ℕ)}
  have hq : Tendsto (fun i : ι ↦ ((i.1.2 : ℕ) : ℝ)) cofinite atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    rw [Filter.tendsto_atTop]
    intro b
    rw [eventually_cofinite]
    refine ((((finite_Iic (2 * b)).prod ((finite_Iio b).preimage
      PNat.coe_injective.injOn))).preimage Subtype.val_injective.injOn).subset ?_
    intro i hi
    have := i.2.2
    have hi' : ¬ b ≤ (i.1.2 : ℕ) := hi
    simp only [mem_preimage, mem_prod, mem_Iic, mem_Iio]
    omega
  have key := hmtp ι (fun i ↦ (i.1.1 : ℝ) / i.1.2) (fun i ↦ (ψ i.1.2 : ℝ) / i.1.2) β
    (fun i ↦ by positivity)
    (squeeze_zero (fun i ↦ by positivity) (fun i ↦ hratio i.1.2)
      (tendsto_inv_atTop_zero.comp hq)) hβ0 hβ1 ?_
  · refine key.trans (dimH_mono ?_)
    rintro y ⟨hy01, hinf⟩
    refine ⟨hy01, (hinf.image Subtype.val_injective.injOn).mono ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨i.2.1, ?_⟩
    rw [mem_ofPred_eq, mem_closedBall, Real.dist_eq] at hi
    exact hi
  · refine hae.mono fun y (hy : y ∈ Icc 0 1 → y ∈ 𝒜 θ) hy01 hfin ↦ ?_
    apply (hy hy01).2
    refine (hfin.image Subtype.val).subset ?_
    rintro ⟨a, q⟩ ⟨hcop, hineq⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast q.pos
    have hθq : (θ q : ℝ) / q = ((ψ q : ℝ) / q) ^ (β : ℝ) := by
      simp only [θ, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div, NNReal.coe_natCast]
      field_simp
    have hlt : ((ψ q : ℝ) / q) ^ (β : ℝ) < 1 := by
      refine Real.rpow_lt_one (by positivity) ?_ (by exact_mod_cast hβ0)
      have h1 : (ψ q : ℝ) / q ≤ ψ q := div_le_self (by positivity) (by exact_mod_cast q.pos)
      have h2 : (ψ q : ℝ) ≤ 1 / 2 := by exact_mod_cast (hψ q).2
      linarith
    have ha : a ≤ 2 * (q : ℕ) := by
      have h1 := natCast_le_mul_of_abs_sub_le hy01.2 hineq
      unfold inequality_1_7 at hineq
      rw [hθq] at h1
      have h2 : (q : ℝ) * (1 + ((ψ q : ℝ) / q) ^ (β : ℝ)) ≤ q * 2 := by gcongr; linarith
      have h3 : (a : ℝ) ≤ ((2 * (q : ℕ) : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    refine ⟨⟨(a, q), hcop, ha⟩, ?_, rfl⟩
    change y ∈ closedBall ((a : ℝ) / q) (((ψ q : ℝ) / q) ^ (β : ℝ))
    rw [mem_closedBall, Real.dist_eq, ← hθq]
    exact hineq

/-- **Lower bound in Koukoulopoulos–Maynard Corollary 3, from Theorem 1 and the mass transference
principle.** Assume the mass transference principle in dimension form
(`MathlibExt.NumberTheory.DuffinSchaeffer.MassTransferenceDimStatement`) and
Koukoulopoulos–Maynard Theorem 1
(`Theorem1Statement`). Then for every function $\psi$ from the positive integers to $[0, 1/2]$,
$\min(s(\psi), 1) \le \dim_{\mathcal{H}} \mathcal{A}(\psi)$. For $0 < \beta < \min(s(\psi), 1)$,
Theorem 1 applied to $\theta(q) = q (\psi(q)/q)^{\beta}$ gives full measure to the limsup set of
the balls $B(a/q, (\psi(q)/q)^{\beta})$, and the mass transference principle gives
$\dim_{\mathcal{H}} \mathcal{A}(\psi) \ge \beta$ (D. Koukoulopoulos and J. Maynard, *On the
Duffin–Schaeffer conjecture*, Corollary 3; V. Beresnevich and S. Velani, *A mass transference
principle and the Duffin–Schaeffer conjecture for Hausdorff measures*, Theorem 2). -/
theorem le_dimH_𝒜_of_massTransference
    (hmtp : MathlibExt.NumberTheory.DuffinSchaeffer.MassTransferenceDimStatement)
    (h : Theorem1Statement) (ψ : ℕ+ → ℝ≥0) (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) :
    min (s_inf ψ) 1 ≤ dimH (𝒜 ψ) := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  lift c to ℝ≥0 using (hc.trans ENNReal.coe_lt_top).ne
  rw [ENNReal.coe_lt_coe, lt_min_iff] at hc
  rcases eq_or_ne c 0 with rfl | h0
  · simp
  exact le_dimH_𝒜_of_lt hmtp h hψ (pos_iff_ne_zero.2 h0) hc.1 hc.2.le

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture
