/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ConstantRelativeMutability

/-! Tests for the constant relative mutability test. The Jukes–Cantor correction and its inverse
meet the theorem's inversion hypothesis whenever the strains' Hamming distance is below $3/4$, so
the Hoeffding bound of the test holds for them; the distance of the witness follows from the
gene's on a one-point time; and the test has level $1/20$ at threshold $\sqrt{\ln 40/(2n)}$. -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ConstantRelativeMutability

open Domains.Biology.ComputationalBiology.ConstantRelativeMutability MeasureTheory
  ProbabilityTheory

/-- The Jukes–Cantor correction $\mathrm{jc}(h) = -\frac34 \ln(1 - \frac43 h)$. -/
noncomputable def jc (h : ℝ) : ℝ := -(3 / 4) * Real.log (1 - 4 * h / 3)

/-- The inverse Jukes–Cantor correction $\mathrm{jc}^{-1}(d) = \frac34 (1 - e^{-4d/3})$. -/
noncomputable def jcInv (d : ℝ) : ℝ := 3 / 4 * (1 - Real.exp (-(4 * d / 3)))

/-- The inverse Jukes–Cantor correction undoes the correction at every $h < 3/4$. -/
theorem jcInv_jc {h : ℝ} (hh : h < 3 / 4) : jcInv (jc h) = h := by
  have hpos : 0 < 1 - 4 * h / 3 := by linarith
  have hexp : -(4 * (-(3 / 4) * Real.log (1 - 4 * h / 3)) / 3) = Real.log (1 - 4 * h / 3) := by
    ring
  rw [jcInv, jc, hexp, Real.exp_log hpos]
  ring

/-- For the Jukes–Cantor correction and its inverse, the strains' observed Hamming distance
deviates from the prediction by more than $\varepsilon \ge 0$ with probability at most
$2 e^{-2 n \varepsilon^2}$ whenever $h_g(S) < 3/4$. -/
example {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (rg rw : T → ℝ) (ρ : ℝ) (hcrm : ∀ t, rg t = ρ * rw t)
    (νR νS : Measure T) (hgR hwR hgS hwS : ℝ) (hgR_eq : jc hgR = ∫ t, rg t ∂νR)
    (hwR_eq : jc hwR = ∫ t, rw t ∂νR) (hgS_eq : jc hgS = ∫ t, rg t ∂νS)
    (hwS_eq : jc hwS = ∫ t, rw t ∂νS) (hgS_lt : hgS < 3 / 4) (hwR_ne : jc hwR ≠ 0) {n : ℕ}
    (D : Fin n → Ω → ℝ) (hind : iIndepFun D μ) (hmeas : ∀ i, AEMeasurable (D i) μ)
    (hD : ∀ i, ∀ᵐ ω ∂μ, D i ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i, μ[D i] = hgS) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε < |(1 / n : ℝ) * ∑ i, D i ω - jcInv (jc hgR / jc hwR * jc hwS)|} ≤
      2 * Real.exp (-2 * n * ε ^ 2) :=
  (hoeffding_crm_test jc jcInv rg rw ρ hcrm νR νS hgR hwR hgS hwS hgR_eq hwR_eq hgS_eq hwS_eq
    (jcInv_jc hgS_lt) hwR_ne D hind hmeas hD hmean).2.2.1 ε hε

/-- On a one-point time with rates $1/2$ and $1/4$ (ratio $2$) and the identity correction, the
distance of the witness is $\mathrm{corr}(1/2)/2$. -/
example :
    ∫ _t, (fun _ : Unit => (1 / 4 : ℝ)) _t ∂(Measure.dirac ()) = id (1 / 2 : ℝ) / 2 := by
  have h := hoeffding_crm_test (μ := Measure.dirac ()) id id
    (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => 1 / 4) 2 (fun _ => by norm_num)
    (Measure.dirac ()) (Measure.dirac ()) (1 / 2) (1 / 4) (1 / 2) (1 / 4)
    (by simp) (by simp) (by simp) (by simp) rfl (by norm_num)
    (fun (_ : Fin 1) (_ : Unit) => (1 / 2 : ℝ)) (iIndepFun.of_subsingleton)
    (fun _ => aemeasurable_const) (fun _ => Filter.Eventually.of_forall fun _ => by norm_num)
    (fun _ => by simp)
  exact h.1 (by norm_num) (Measure.dirac ()) (1 / 2) (by simp)

/-- The test has level $1/20$: the deviation exceeds the threshold at $\delta_r = 1/20$ with
probability at most $1/20$. -/
example {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (corr corrInv : ℝ → ℝ) (rg rw : T → ℝ) (ρ : ℝ)
    (hcrm : ∀ t, rg t = ρ * rw t) (νR νS : Measure T) (hgR hwR hgS hwS : ℝ)
    (hgR_eq : corr hgR = ∫ t, rg t ∂νR) (hwR_eq : corr hwR = ∫ t, rw t ∂νR)
    (hgS_eq : corr hgS = ∫ t, rg t ∂νS) (hwS_eq : corr hwS = ∫ t, rw t ∂νS)
    (hinv : corrInv (corr hgS) = hgS) (hwR_ne : corr hwR ≠ 0) {n : ℕ} (hn : 0 < n)
    (D : Fin n → Ω → ℝ) (hind : iIndepFun D μ) (hmeas : ∀ i, AEMeasurable (D i) μ)
    (hD : ∀ i, ∀ᵐ ω ∂μ, D i ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i, μ[D i] = hgS) :
    μ.real {ω | √(Real.log (2 / (1 / 20)) / (2 * n)) <
      |(1 / n : ℝ) * ∑ i, D i ω - corrInv (corr hgR / corr hwR * corr hwS)|} ≤ 1 / 20 :=
  (hoeffding_crm_test corr corrInv rg rw ρ hcrm νR νS hgR hwR hgS hwS hgR_eq hwR_eq hgS_eq
    hwS_eq hinv hwR_ne D hind hmeas hD hmean).2.2.2 (1 / 20) (by norm_num) hn

end DomainsTest.Biology.ComputationalBiology.ConstantRelativeMutability
